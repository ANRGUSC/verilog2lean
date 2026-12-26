"""Prove facts about every cycle by induction, with a SAT solver and Lean.

The search starts from many guesses (mine.py) and drops every guess that the
solver refutes, until the rest holds after a reset and is preserved by each
clock edge. The solver's final proofs are then replayed by Lean's kernel, which
rebuilds all clauses from the circuit itself (Verilog2Lean/Induct.lean)."""
from collections import Counter, deque, namedtuple
import functools
import random

from .clock import clock
from .blast import Blaster, emit, lookup
from .bounds import widen
from .expr import Unsupported, numeral
from .inductive import Engine
from .mine import implies, ASSERTED, Fact, Miner, const, eq, no, shifted, wire
from .queues import Finder, laws
from .refute import Clauses, Limit, SPARE, lean_steps, solve
from .slim import slim
from .simulate import Coder, HELPERS, Simulator, named_wires
from .sweep import settled

WEIGHT = 9000       # Most gates behind one guess.
TOTAL = 40000       # Most gates in one solver call.
MOST = 400000       # The same for encodings of any kind, about half a gigabyte of clauses.


def reads(t, out):
    if t[0] == "input":
        out.append(t)
    elif t[0] != "lit":
        for x in t:
            if type(x) is tuple:
                reads(x, out)
    return out


def reach(t):
    """How many low bits of a term can vary."""
    if t[0] == "lit":
        return 0
    if t[0] == "zext":
        return reach(t[2])
    if t[0] == "bin" and t[2] in ("shl", "mul") and t[4][0] == "lit":
        more = t[4][2] if t[2] == "shl" else t[4][2].bit_length()
        return min(t[1], reach(t[3]) + more)
    return t[1]


def idle(t):
    """How many low bits of a term are always zero."""
    if t[0] == "lit":
        return t[1] if not t[2] else (t[2] & -t[2]).bit_length() - 1
    if t[0] == "zext":
        return idle(t[2])
    if t[0] == "bin" and t[2] in ("shl", "mul") and t[4][0] == "lit":
        return min(t[1], idle(t[3]) + (t[4][2] if t[2] == "shl" else idle(t[4])))
    return 0


def weight(t, need=None):
    """About the number of gates that a term needs, if only some of its bits are read."""
    if t[0] in ("input", "lit"):
        return 0
    if t[0] == "slice":
        return weight(t[3], t[2]+t[1])
    n = sum(weight(x) for x in t if type(x) is tuple)
    if t[0] == "mux":
        return n + t[1]
    if t[0] == "cmp":
        return n + 2*t[3][1]
    if t[0] != "bin":
        return n
    op, w = t[2], t[1]
    if op == "shl":     # Bits that no stage has reached stay constant.
        return n + sum(min(w, reach(t[3]) + (2 << k)) for k in range(idle(t[4]), min(reach(t[4]), w)))
    if op in ("lshr", "ashr"):
        steps = range(idle(t[4]), min(reach(t[4]), w))
        if op == "ashr" or need is None or need >= w:
            return n + w*len(steps)
        for k in steps:         # Each step doubles the bits that it needs.
            n, need = n + need, min(w, need + (1 << k))
        return n
    if op == "mul":
        return n + 3*w*(bin(t[4][2]).count("1") if t[4][0] == "lit" else w if w <= 10 else 1)
    return n + w*(3 if op in ("add", "sub") else 1)


TRACE = False


class Judge:
    """Facts as Python functions of the values of one or two samples."""
    def __init__(self, sim, facts):
        self.facts = facts
        single = [f for f in facts if not f.step]
        double = [f for f in facts if f.step]
        self.one = self.compile(sim, single, False)
        self.two = self.compile(sim, double, True)

    @staticmethod
    def compile(sim, facts, step):
        if not facts:
            return lambda *views: []
        coder, used = Coder(), set()
        rows = []
        for f in facts:
            used.update(t[2] for t in reads(f.term, []))
            rows.append(coder.code(f.term))
        head = ["def judge(a, b=None):"]
        for i in sorted(used):
            head.append(f" w{i} = {'ab'[i % 2]}[{sim.place[i//2]}]" if step else f" w{i} = a[{sim.place[i]}]")
        body = [" " + x for x in coder.lines] + [" return [" + ", ".join(rows) + "]"]
        space = dict(HELPERS)
        exec(compile("\n".join(head+body), "<facts>", "exec"), space)
        judge = space["judge"]
        return lambda *views: [f for f, ok in zip(facts, judge(*views)) if not ok]


class Prover:
    def __init__(self, circuit, sim=None):
        self.c = circuit
        self.sim = sim or Simulator(circuit)
        self.gates = {i: e.tree for i, e in circuit.bindings["gates"]}
        self.outputs = {i: e.tree for i, e in circuit.bindings["outputs"]}
        self.next = {i: e.tree for i, e in circuit.bindings["next"]}
        self.order = {i: k for k, i in enumerate(self.next)}
        self.known, self.calls = {}, 0
        # Leaving out an assumption is always sound, so very large ones do not take part.
        self.assumed = [t for t in (wire(1, i) for i in sorted(self.sim.assumed))
                        if self.cone([(1, t)], 2, WEIGHT) is not None]

    def reading(self, t):
        return reads(t, [])

    def heft(self, t):
        return weight(t)

    def judge(self, facts):
        return Judge(self.sim, facts)

    def judge_terms(self, terms):
        return Judge(self.sim, [Fact(t, "") for t in terms])

    def info(self, t_id, bank):
        key = (bank, t_id)
        if key not in self.known:
            t = getattr(self, bank)[t_id]
            self.known[key] = (sorted({(x[1], x[2]) for x in reads(t, [])}), weight(t))
        return self.known[key]

    # Unrolling

    def cone(self, roots, k, cap=None):
        """Parts of each sample behind terms given as (sample, term). Sample None means
        a term over the whole window. None if it needs more than cap variables."""
        parts = [dict(free={}, gates=set(), outputs=set(), next=set()) for _ in range(k)]
        total, todo, seen = 0, [], set()
        for f, t in roots:
            total += weight(t)
            for x in reads(t, []):
                todo.append((x[1], *((x[2], f) if f is not None else (x[2]//k, x[2] % k))))
        while todo:
            w, i, f = todo.pop()
            if (i, f) in seen:
                continue
            seen.add((i, f))
            if i in self.gates or i in self.outputs:
                bank = "gates" if i in self.gates else "outputs"
                parts[f][bank].add(i)
                more, n = self.info(i, bank)
                todo += [(v, j, f) for v, j in more]
            elif i in self.next and f > 0:
                parts[f-1]["next"].add(i)
                more, n = self.info(i, "next")
                todo += [(v, j, f-1) for v, j in more]
            else:
                parts[f]["free"][i] = w
                n = w
            total += n
            if cap is not None and total > cap:
                return None
        for p in parts:
            p["free"] = sorted((i, w) for i, w in p["free"].items())
            p["gates"], p["outputs"] = sorted(p["gates"]), sorted(p["outputs"])
            p["next"] = sorted(p["next"], key=self.order.get)
        return parts

    def behind(self, term):
        """The gates behind a term in its own sample, and the registers and inputs that they read."""
        gates, leaves, todo = set(), set(), [x[2] for x in reads(term, [])]
        while todo:
            i = todo.pop()
            if i in gates or i in leaves:
                continue
            bank = "gates" if i in self.gates else "outputs" if i in self.outputs else None
            if bank is None:
                leaves.add(i)
                continue
            gates.add(i)
            todo += [j for _, j in self.info(i, bank)[0]]
        return gates, leaves

    @functools.cached_property
    def cuts(self):
        """Bits of each wire at which some expression begins or ends to read it, also through choices and registers."""
        out, todo = {}, []
        def read(t, cuts):
            """The bits `cuts` of the term matter."""
            tag, w = t[0], t[1]
            cuts = {c for c in cuts if 0 < c < w}
            if tag == "input":
                have = out.setdefault(t[2], set())
                if cuts - have and len(have) < 32:
                    have |= cuts
                    todo.append(t[2])
            elif tag == "slice":
                read(t[3], {t[2], t[2]+w} | {t[2]+c for c in cuts})
            elif tag == "cat":
                n = t[3][1]
                read(t[2], {c-n for c in cuts})
                read(t[3], cuts)
            elif tag == "mux":
                read(t[2], ())
                read(t[3], cuts)
                read(t[4], cuts)
            elif tag == "zext" or tag == "inv" or tag == "sext":
                read(t[2], cuts)
            elif tag in ("bin", "cmp"):
                same = cuts if tag == "bin" and t[2] in ("and", "or", "xor") else ()
                read(t[3], same)
                read(t[4], same)
        for bank in (self.gates, self.outputs, self.next):
            for t in bank.values():
                read(t, ())
        while todo:
            i = todo.pop()
            t = self.gates.get(i) or self.next.get(i)
            if t:
                read(t, out[i])
        def shown(t, depth=0):
            """The bits that matter in the wires that a word copies."""
            if t[0] == "input":
                more = shown(self.gates[t[2]], depth+1) if t[2] in self.gates and depth < 12 else set()
                return out.get(t[2], set()) | more
            if t[0] == "cat":
                return {c + t[3][1] for c in shown(t[2], depth+1)} | {t[3][1]} | shown(t[3], depth+1)
            if t[0] == "mux":
                return shown(t[3], depth+1) | shown(t[4], depth+1)
            if t[0] == "slice":
                return {c - t[2] for c in shown(t[3], depth+1) if t[2] < c < t[2]+t[1]}
            return set()
        for i, t in self.next.items():
            out[i] = out.get(i, set()) | shown(t)
        return out

    @functools.cached_property
    def surroundings(self):
        """For each assumption the registers and inputs that it reads, without those that most of them read."""
        rows = [self.behind(t)[1] for t in self.assumed]
        often = Counter(i for r in rows for i in r)
        return [{i for i in r if often[i] <= max(8, len(rows)//3)} for r in rows]

    def around(self, roots, k):
        """The assumptions that share a register or an input with some terms, as (sample, number, term).
        Leaving out the others can lose a proof and never makes one wrong."""
        every = [(f, n, t) for f in range(k) for n, t in enumerate(self.assumed)]
        if len(self.assumed) <= 24:
            return every
        leaves = [set() for _ in range(k)]
        for f, p in enumerate(self.cone(roots, k)):
            leaves[f].update(i for i, _ in p["free"])
            if f+1 < k:
                leaves[f+1].update(p["next"])
        return [(f, n, t) for f, n, t in every if not self.surroundings[n] or self.surroundings[n] & leaves[f]]

    def jobs(self, parts):
        out = []
        for f, p in enumerate(parts):
            out += [("free", w, f, i) for i, w in p["free"]]
            for bank in ("gates", "outputs"):
                table = getattr(self, bank)
                out += [("wire", table[i][1], f, i, f, table[i]) for i in p[bank]]
            if f+1 < len(parts):
                out += [("wire", self.next[i][1], f+1, i, f, self.next[i]) for i in p["next"]]
        return out

    # Search

    def encode(self, facts, k):
        """Clauses of the window with a literal for each fact, given as (key, sample, term)."""
        roots = [(f, t) for _, f, t in facts]
        parts = self.cone(roots, k, MOST)
        if parts is None:       # Such a large memory would fill the computer's own.
            raise Limit("too much logic for one question")
        b, o, table = Blaster(tight=True), SPARE+1, {}
        for job in self.jobs(parts):
            if job[0] == "free":
                _, w, f, i = job
                table[k*i+f] = [2*(o+j) for j in range(w)]
                o += w
            else:
                _, w, f, i, src, t = job
                table[k*i+f], o = b.blast(lambda j: table[k*j+src], t, o)
        lits = {}
        for key, f, t in facts:
            word, o = b.blast(lookup(table, k, (("at", f) if f is not None else ("over",))), t, o)
            lits[key] = word[-1]
        return Clauses(b.out), o, table, lits

    def sample(self, table, model, k, f, rng, base=None):
        """State and inputs of one sample in a solver model. Bits without a variable are random, or as in the sample `base`."""
        def value(i, w):
            word = table.get(k*i+f)
            if word is None:
                return rng.getrandbits(w) if base is None else base[self.sim.place[i]]
            v = 0
            for j, l in enumerate(word):
                v |= int(l == 65 or l > 65 and model[l >> 1] != (l & 1)) << j
            return v
        return (tuple(value(i, w) for i, w in self.sim.registers), tuple(value(i, w) for i, w in self.sim.inputs))

    def ask(self, clauses, variables, units, goal, seconds=20):
        return self.solve(clauses, seconds, variables, [*((u,) for u in units), tuple(goal)])

    def solve(self, clauses, seconds, variables, more):
        self.calls += 1
        return solve(clauses, seconds, variables=variables, more=more)[0]

    @staticmethod
    def true(model, l):
        return l == 65 or l > 65 and model[l >> 1] != (l & 1)

    def guided(self, start, initial, rng, count=20, length=48, seconds=8, given=()):
        """Runs that meet assumptions which random inputs hardly ever meet. Often the inputs of the last
        sample are allowed again, and so are a few changes. If not, the solver completes random suggestions.
        The runs in `given` are prolonged first."""
        deadline, sim, out = clock() + seconds, self.sim, []
        begin, resets = self.beginning(start, initial, []), dict(start)
        a = [(("assume", n), 0, t) for n, t in enumerate(self.assumed)] + [(("begin", n), 0, t) for n, t in enumerate(begin)]
        clauses, variables, table, lits = self.encode(a, 1)
        must = [l for key, l in lits.items() if key[0] == "assume"]
        def bits(wires, values):
            return [l ^ 1 ^ (v >> j & 1) for (i, _), v in zip(wires, values) for j, l in enumerate(table.get(i, ()))]
        def complete(units, wish):
            for share in (1, .7, .4, 0):
                some = [l for l in wish if rng.random() < share]
                if clock() > deadline:
                    return None
                model = self.ask(clauses, variables, units + some, [65], 5)
                if model is not None:
                    return model
            return None
        def allowed(state, u):
            view, after = sim.cycle(state, u)
            return (view, after) if self.assumptions(view) else None
        fresh = lambda i, w, state: sim.word(rng, w, state, i) if w > 1 else int(rng.random() < .5)
        sim.runs(start, initial, count=0)    # Prepare the pools of likely words.
        given = list(given)
        while (given or len(out) < count) and clock() < deadline:
            run, state, u, calm, still = [], None, None, rng.choice((1, 2, 4, 8)), 0
            if given:
                run, still = list(given.pop()), rng.choice((0, 2, 4))     # Stay in the state for a while.
                last = run[-1]
                u = tuple(last[sim.place[i]] for i, _ in sim.inputs)
                state = sim.cycle(tuple(last[sim.place[i]] for i, _ in sim.registers), u)[1]
            for t in range(len(run), len(run)+length):
                step = None
                if u is not None:       # Change the last inputs, one after the other.
                    u = tuple(1-resets[i] if i in resets and i not in sim.events else v for (i, _), v in zip(sim.inputs, u))
                    step = allowed(state, u)
                    still -= 1
                    for k in rng.sample(range(len(u)), min(len(u), calm)) if step and still < 0 else ():
                        i, w = sim.inputs[k]
                        if i not in resets or i in sim.events:
                            other = (*u[:k], 1-u[k] if w == 1 else fresh(i, w, state), *u[k+1:])
                            more = allowed(state, other)
                            if more:
                                step, u = more, other
                if step is None:
                    u = tuple(fresh(i, w, state) for i, w in sim.inputs)
                    fixed = must + (bits(sim.registers, state) if t else [l for key, l in lits.items() if key[0] == "begin"])
                    model = complete(fixed, bits(sim.inputs, u))
                    if model is None:
                        break
                    first, new = self.sample(table, model, 1, 0, rng)
                    if t == 0:
                        state = first if initial is None else tuple(initial.get(i, v) for (i, _), v in zip(sim.registers, first))
                    # Inputs that no assumption reads keep their random values.
                    u = tuple(b if i in table else a for (i, _), a, b in zip(sim.inputs, u, new))
                    if t == 0 and initial is None:
                        u = tuple(resets.get(i, v) for (i, _), v in zip(sim.inputs, u))
                    step = allowed(state, u)
                if step is None:
                    break
                run.append(step[0])
                state = step[1]
            if len(run) > 1:
                out.append(run)
            elif not run:
                break
        return out

    def disguised(self, run, rng):
        """The same run with other data: each wide input keeps some changed low bits in all samples.
        So words that stay the same still do, and the high bits of an address too. None if an assumption then fails."""
        sim, out = self.sim, []
        masks = [rng.getrandbits(w*3//4) if w > 3 else 0 for _, w in sim.inputs]
        state = tuple(run[0][sim.place[i]] for i, _ in sim.registers)
        for v in run:
            view, state = sim.cycle(state, tuple(v[sim.place[i]] ^ m for (i, _), m in zip(sim.inputs, masks)))
            if not self.assumptions(view):
                return None
            out.append(view)
        return out

    def assumptions(self, view):
        return all(view[self.sim.place[t[2]]] for t in self.assumed)

    def variants(self, table, model, k, rng, count):
        """A solver model as (state, inputs, later inputs), then variants with some bits changed."""
        state, u = self.sample(table, model, k, 0, rng)
        _, w = self.sample(table, model, k, 1, rng) if k > 1 else (None, tuple(rng.getrandbits(n) for _, n in self.sim.inputs))
        yield state, u, w
        def shake(values, wires, odds):
            out = list(values)
            for j, (_, n) in enumerate(wires):
                if rng.random() < odds:
                    out[j] = rng.getrandbits(n) if rng.random() < .5 else out[j] ^ 1 << rng.randrange(n)
            return tuple(out)
        for n in range(count):
            odds = (.03, .1, .3)[n % 3]
            yield shake(state, self.sim.registers, odds), shake(u, self.sim.inputs, odds*2), shake(w, self.sim.inputs, .5)

    def deepen(self, proved, open_, start, initial, depth, deadline, first=None, hold=1):
        """Facts that hold in the next cycle if all hold in several cycles in a row, and that
        hold in as many cycles from the start. Returns the largest such set that it finds."""
        live, first = [*proved, *open_], first if first is not None else 0 if initial is not None else 1
        if self.cone([(depth, f.term) for f in live], depth+1, MOST) is None:
            return None
        index = {id(f): n for n, f in enumerate(live)}
        def system(k, begin=()):
            a = [((n, f), f, g.term) for n, g in enumerate(live) for f in range(k)]
            a += [(("begin", n), f, t) for n, (f, t) in enumerate(begin)]
            a += [(("assume", f, n), f, t) for f, n, t in self.around([(f, t) for _, f, t in a], k)]
            return self.encode(a, k)
        step, base = system(depth+1), system(first+depth, self.opening(start, initial, live, depth, hold))
        fixed = [[l for key, l in x[3].items() if type(key[0]) is str] for x in (step, base)]
        stable = 0
        while live and stable < 2:
            left = deadline - clock()
            if left < .5:
                return None
            clauses, variables, _, lits = base if stable else step
            if stable:
                frames, units = range(first, first+depth), fixed[1]
            else:
                frames, units = [depth], fixed[0] + [lits[index[id(f)], k] for f in live for k in range(depth)]
            model = self.ask(clauses, variables, units, [lits[index[id(f)], k] ^ 1 for f in live for k in frames], left)
            if model is None:
                stable += 1
                continue
            live = [f for f in live if all(self.true(model, lits[index[id(f)], k]) for k in frames)]
            stable = 0
        return live

    def strengthen(self, engine, invariant, goals, atoms, full, option, deadline, rng, rounds=400):
        """Look for the facts that some goals lack to be preserved by every cycle.

        A counterexample to a step begins in a state that meets all facts so far. If no
        sample of the random runs resembles it, a clause over the conditions `atoms`
        excludes it: each condition has the set of samples where it holds, and `full` is
        the set of all samples. Such a clause is a new guess, and has to be preserved in
        turn. Returns the largest set with everything proved, or None."""
        base = [*invariant, *goals]
        if not atoms or self.cone([(1, f.term) for f in base], 2, 4*TOTAL) is None:
            return None
        a = [((n, f), f, g.term) for n, g in enumerate(base) for f in (0, 1)]
        a += [(("atom", f, n), f, x.term) for f in (0, 1) for n, x in enumerate(atoms)]
        a += [(("assume", f, n), f, t) for f, n, t in self.around([(f, t) for _, f, t in a], 2)]
        clauses, top, _, lits = self.encode(a, 2)
        clauses += [(l,) for key, l in lits.items() if key[0] == "assume"]
        at = [[lits["atom", f, n] for n in range(len(atoms))] for f in (0, 1)]
        live = {n: (lits[n, 0], lits[n, 1]) for n in range(len(base))}      # Literals before and after the step.
        lemmas, dead, known = {}, set(), {}
        closed = False
        for turn in range(rounds):
            if clock() > deadline:
                break
            units = [x for x, _ in live.values()]
            # Without an answer in time the whole attempt ends, by Limit.
            model = self.ask(clauses, top, units, [y ^ 1 for _, y in live.values()], max(1, deadline-clock()))
            if model is None:
                closed = True
                break
            state = [n if self.true(model, at[0][n]) else ~n for n in range(len(atoms))]
            mask = lambda l: atoms[l].mask if l >= 0 else full ^ atoms[~l].mask
            added, everything = 0, full
            for l in state:
                everything &= mask(l)
            if not everything:
                found = set()
                for trial in range(6):
                    order, cube, left = list(state), [], full
                    rng.shuffle(order)
                    # Take the condition that excludes most samples, among a random part of them.
                    while left:
                        part = order if trial == 0 else order[:max(8, len(order)//3)]
                        best = min(part, key=lambda l: (left & mask(l)).bit_count())
                        if left & mask(best) == left:
                            best = min(order, key=lambda l: (left & mask(l)).bit_count())
                        cube.append(best)
                        left &= mask(best)
                        rng.shuffle(order)
                    for l in list(cube):
                        rest = full
                        for m in cube:
                            rest &= mask(m) if m != l else full
                        if not rest:
                            cube.remove(l)
                    found.add(tuple(sorted(cube)))
                value = lambda f, l: at[f][l] if l >= 0 else at[f][~l] ^ 1
                ready = []
                for cube in sorted(found - set(known), key=len)[:4]:
                    before, after, top = 2*top, 2*top+2, top+2
                    # Each new variable is true exactly if the clause holds.
                    for v, f in ((before, 0), (after, 1)):
                        clauses.append((v ^ 1, *(value(f, l) ^ 1 for l in cube)))
                        clauses += [(v, value(f, l)) for l in cube]
                    known[cube] = len(base) + len(known)
                    ready.append((known[cube], before, after, cube))
                # A clause that the step preserves at once needs no others.
                for key, before, after, cube in ready:
                    try:
                        if self.ask(clauses, top, units + [before], [after ^ 1], 2) is None:
                            ready = [(key, before, after, cube)]
                            break
                    except Limit:
                        break
                for key, before, after, cube in ready[:2]:
                    live[key], lemmas[key] = (before, after), cube
                    added += 1
            if not added:
                # The state looks like one that a run reaches, so what fails after it is hopeless here.
                bad = [n for n, (_, y) in live.items() if not self.true(model, y)]
                for n in bad:
                    del live[n]
                    dead.add(n)
                if all(n in dead for n in range(len(invariant), len(base))):
                    return None
        if TRACE:
            print(f"strengthen: {goals[0].text}: {turn} rounds, {len(lemmas)} clauses, {len(atoms)} conditions, closed: {closed}")
        if not closed:
            return None
        term = lambda l: atoms[l].term if l >= 0 else no(atoms[~l].term)
        said = lambda l: atoms[l].text if l >= 0 else f"not {atoms[~l].text}"
        facts = [base[n] for n in live if n < len(base)]
        for key, cube in lemmas.items():
            if key in live:
                facts.append(Fact(no(term(cube[0])) if len(cube) == 1 else implies([term(l) for l in cube[:-1]], no(term(cube[-1]))),
                                  "not (" + " and ".join(map(said, cube)) + ")", rank=3))
        facts += [f for n, f in enumerate(invariant) if n not in live]
        facts = engine.entered(facts, option, deadline + 5)
        return facts and engine.preserved(facts, deadline + 10)

    def implied(self, facts, invariant, given, deadline, rng):
        live = list(facts)
        a = [((n,), None if f.step else 0, f.term) for n, f in enumerate(live)]
        a += [(("given", f, n), f, g.term) for f in (0, 1) for n, g in enumerate(invariant)]
        a += [(("assume", f, n), f, t) for f, n, t in self.around([(f, t) for _, f, t in a], 2)]
        clauses, variables, table, lits = self.encode(a, 2)
        fixed = [l for key, l in lits.items() if len(key) == 3]
        index = {id(f): n for n, f in enumerate(live)}
        while live:
            left = deadline - clock()
            if left < .2:
                return None
            model = self.ask(clauses, variables, fixed, [lits[index[id(f)],] ^ 1 for f in live], min(20, left+1))
            if model is None:
                return live
            bad, judge = {id(f) for f in live if not self.true(model, lits[index[id(f)],])}, Judge(self.sim, live)
            for state, u, w in self.variants(table, model, 2, rng, 150):
                before, after = self.sim.cycle(state, u)
                if not self.assumptions(before) or given.one(before):
                    continue
                bad |= {id(f) for f in judge.one(before)}
                later, _ = self.sim.cycle(after, w)
                if self.assumptions(later) and not given.one(later):
                    bad |= {id(f) for f in judge.two(before, later)}
            live = [f for f in live if id(f) not in bad]
        return live

    def queue(self, rows, invariant, deadline, rng):
        """Whether all laws of a queue follow from the invariant."""
        given, todo = Judge(self.sim, invariant), [rows[k:k+8] for k in range(0, len(rows), 8)]
        while todo:
            group = todo.pop(0)
            try:
                kept = self.implied(group, invariant, given, deadline, rng)
            except Limit:
                kept = None
            if kept is None and len(group) > 1 and clock() < deadline:
                todo[:0] = [group[:len(group)//2], group[len(group)//2:]]
            elif kept is None or len(kept) < len(group):
                return False
        return True

    def distinct(self, facts, given, deadline):
        """Drop facts that follow from the others without the circuit."""
        if len(facts) < 2 and not given:
            return facts
        gates, outputs, following = self.gates, self.outputs, self.next
        self.gates, self.outputs, self.next = {}, {}, {}
        try:
            a = [((n,), None if f.step else 0, f.term) for n, f in enumerate(facts)]
            a += [(("given", n, k), k, f.term) for n, f in enumerate(given) for k in (0, 1)]
            clauses, variables, _, lits = self.encode(a, 2)
        finally:
            self.gates, self.outputs, self.next = gates, outputs, following
        clauses += [(l,) for key, l in lits.items() if len(key) == 3]
        keep = set(range(len(facts)))
        for n in sorted((n for n in keep if facts[n].rank != ASSERTED), key=lambda n: (facts[n].rank, -len(facts[n].text), -n)):
            if clock() > deadline:
                break
            try:
                model = self.ask(clauses, variables, [lits[m,] for m in keep if m != n], [lits[n,] ^ 1], 2)
            except Limit:
                continue
            if model is None:
                keep.discard(n)
        return [f for n, f in enumerate(facts) if n in keep]

    def beginning(self, start, initial, facts, depth=1):
        """Terms for the first sample. Of the initial values only those that the facts can see."""
        if initial is None:
            return [wire(1, i) if v else no(wire(1, i)) for i, v in start]
        parts = self.cone([(k, t) for k in range(depth) for t in [*(f.term for f in facts), *self.assumed]], depth)
        return [eq(wire(w, i), const(w, initial[i])) for i, w in parts[0]["free"] if i in initial]

    def opening(self, start, initial, facts, depth=1, hold=1):
        """The same with their samples. The start inputs last for `hold` samples."""
        return [(f, t) for f in range(hold) for t in self.beginning(start, initial, facts, depth)]

    def settling(self, reset):
        """The values that a reset gives, without registers whose logic is too large for a proof."""
        begin, values = reset_facts(self, reset)
        keep = [(i, t) for i, t in zip(reset["values"], values) if self.cone([(0, t) for t in begin] + [(1, t)], 2, 2*WEIGHT) is not None]
        while keep and self.cone([(0, t) for t in begin] + [(1, t) for _, t in keep], 2, 2*TOTAL) is None:
            keep = keep[:len(keep)*2//3]
        return {i: reset["values"][i] for i, _ in keep}

    def affordable(self, facts, step=False):
        """Drop guesses that depend on too much logic. Assertions of the source may cost more."""
        return [f for f in facts if self.cone([(None if f.step else 0 if step else 1, f.term)], 2,
                                              3*TOTAL if f.rank == ASSERTED else WEIGHT) is not None]


def screen(sim, facts, runs, first):
    """Guesses that hold in all samples."""
    bad = set()
    live = facts
    for r in runs:
        judge = Judge(sim, live)
        for k in range(first, len(r)):
            bad |= {id(f) for f in judge.one(r[k])}
            if k+1 < len(r):
                bad |= {id(f) for f in judge.two(r[k], r[k+1])}
        if bad:
            live = [f for f in live if id(f) not in bad]
            bad = set()
    return live


Option = namedtuple("Option", "start initial first hold")
Option.__doc__ = """A way to begin: input values during the first `hold` samples, usually a reset, or declared initial
values of registers, or neither. Facts are claimed from sample `first` on."""


def initial_values(circuit):
    """Registers with a declared initial value for every bit."""
    out = {}
    for r in circuit.info["registers"]:
        init = r.get("init")
        if init is not None and "x" not in init and r["width"] <= 4096:
            out[r["id"]] = int(init, 2)
    return out


def beginnings(circuit, starts, following):
    """Ways to begin. A reset lasts for several samples if it needs them to reach more registers.
    Without any reset or initial value, facts may still hold after a few samples from any state."""
    out, best = [], None
    for start in starts:
        values, _ = settled(circuit, start, following)
        if values and (best is None or len(values) > len(best[0])):
            best = (values, start)
    if best:
        values, start = best
        hold = k = 1
        while k < 8:
            more, _ = settled(circuit, start, following, values)
            if len(more) > len(values):
                hold = k+1
            elif more == values:
                break
            values, k = more, k+1
        out.append(Option(start, None, hold, hold))
    initial = initial_values(circuit)
    if initial:
        out.append(Option((), initial, 0, 1))
    if not out:
        out.append(Option((), None, depth(circuit, following), 1))
        load = loading(circuit, following)
        if load:
            out.append(Option((load,), None, 1, 1))
    return out


def loading(circuit, following):
    """The value of a one-bit input that gives most registers a new value, whatever they held before, if they
    otherwise can keep the old one. The output register of a table with an enable is an example. None if there is no such input."""
    gates = {i: e.tree for i, e in circuit.bindings["gates"]}
    def reading(known):
        """For each register, the registers that its next value reads if some input is known."""
        done = {}
        def look(t):
            """The value of a term, if it is certain, and the registers behind it."""
            tag, w = t[0], t[1]
            if tag == "lit":
                return t[2], frozenset()
            if tag == "input":
                i = t[2]
                if i in known:
                    return known[i], frozenset()
                if i in gates:
                    if i not in done:
                        done[i] = look(gates[i])
                    return done[i]
                return None, frozenset([i]) if i in following else frozenset()
            if tag == "mux":
                s, more = look(t[2])
                if s is not None:
                    return look(t[3] if s else t[4])
                return None, more | look(t[3])[1] | look(t[4])[1]
            parts = [look(x) for x in t if type(x) is tuple]
            if tag == "inv" and parts[0][0] is not None:
                return parts[0][0] ^ (1 << w) - 1, frozenset()
            if tag == "bin" and t[2] in ("and", "or"):
                strong = 0 if t[2] == "and" else (1 << w) - 1
                if any(v == strong for v, _ in parts):
                    return strong, frozenset()
            return None, frozenset().union(*(r for _, r in parts))
        return {i: look(t)[1] for i, t in following.items()}
    always, best = reading({}), (0, None)
    for r in circuit.info["inputs"]:
        for v in (1, 0) if r["width"] == 1 else ():
            now = reading({r["id"]: v})
            fresh = sum(i in always[i] and not now[i] for i in following)
            if fresh > best[0]:
                best = fresh, (r["id"], v)
    return best[1]


def depth(circuit, following, most=4):
    """Samples until the registers of a pipeline no longer depend on their first values."""
    gates, behind = {i: e.tree for i, e in circuit.bindings["gates"]}, {}
    for i, t in following.items():
        seen, todo = set(), [x[2] for x in reads(t, [])]
        while todo:
            j = todo.pop()
            if j not in seen:
                seen.add(j)
                if j in gates:
                    todo += [x[2] for x in reads(gates[j], [])]
        behind[i] = seen & following.keys()
    level, late = {i: 1 for i in following}, {i for i in following if i in behind[i]}
    for _ in range(most):
        for i in following:
            level[i] = max(level[i], 1 + max((level[j] for j in behind[i] if j not in late), default=0))
    return min(most, max((n for i, n in level.items() if i not in late), default=1))


class Result:
    """Facts that the solver confirmed, with the way the circuit begins."""
    def __init__(self, prover, option, invariant, relations):
        self.prover, self.option = prover, option
        self.start, self.initial, self.first, self.hold = option
        self.invariant, self.relations, self.groups, self.parts = invariant, relations, [], []
        self.stages = []    # How many parts each stage of the proof has.
        self.engine = None
        self.queues = []    # Queues with their laws.
        self.shallow = []   # Smaller invariants with their depths, if this one needs more cycles.
        self.depth = 1      # Cycles in a row that the induction assumes.
        self.witness = 0    # Length of a random run that meets the start and all assumptions.

    @property
    def links(self):
        """All facts about one or two samples."""
        return self.relations + [f for _, rows in self.queues for f in rows]

    @property
    def score(self):
        return 100*bool(self.invariant) + 2*len(self.invariant) + len(self.relations) + 20*len(self.queues) + \
            50*sum(f.rank == ASSERTED for f in self.invariant)


def attempt(search, *args):
    """The result of a search, or None if the solver ran out of time."""
    try:
        return search(*args)
    except Limit:
        return None


def union(*sets):
    """Sets that are each preserved are preserved together."""
    return list({id(f): f for facts in sets for f in facts or ()}.values())


def discover(circuit, starts, seconds=60, seed=1):
    """The best set of proved facts over the possible beginnings, or None."""
    if not circuit.bindings["next"]:
        return None
    prover, rng = Prover(circuit), random.Random(seed)
    engine = Engine(prover, rng)
    deadline, best = clock() + seconds, None
    options = beginnings(circuit, starts, prover.next)
    for n, option in enumerate(options):
        left = deadline - clock()
        if best and left < seconds*.2:
            break
        result = explore(prover, engine, option, clock() + left*(.65 if n+1 < len(options) else 1), seed)
        if result and result.score and (best is None or result.score > best.score):
            best = result
    return best


def reached(prover, option, runs, rng, seconds=6, most=24, pairs=400):
    """More runs, in which small registers have values, or pairs of values, that they had rarely or never,
    if the solver finds a way. Without them the samples suggest too few facts, or false ones."""
    from .falsify import Falsifier
    sim, missing = prover.sim, []
    kind = {r["id"]: r["kind"] for r in prover.c.info["registers"]}
    small = sorted(((w, i) for i, w in sim.registers if w <= 3 and kind[i] != "$previous"))[:3*most]
    def count(runs):
        views = [(r, t) for r in runs for t in range(option.first, len(r))]
        return views, {i: [r[t][sim.place[i]] for r, t in views] for _, i in small}
    def more(runs, copies, length):
        """Go on from samples in which a register has a rare value."""
        views, column = count(runs)
        rare = [(n, i, v) for _, i in small for v, n in Counter(column[i]).items() if n < len(views)*.04]
        begun = []
        for n, i, v in sorted(rare)[:12]:
            at = [k for k, x in enumerate(column[i]) if x == v]
            begun += [r[:t+1] for r, t in (views[k] for k in rng.choices(at, k=copies))]
        return prolong(begun, length)
    def prolong(begun, length):
        begun = [prover.disguised(r, rng) or r for r in begun]
        return attempt(prover.guided, option.start, option.initial, rng, 0, length, seconds, begun) or [] if begun else []
    views, column = count(runs)
    missing += [[(i, w, v)] for w, i in small if len(set(column[i])) == 1 for v in range(1 << w) if v != column[i][0]]
    # States come before flags, and one of several registers that show the same is enough.
    moving = [(w, i) for w, i in {tuple(column[i]): (w, i) for w, i in small[::-1] if len(set(column[i])) > 1}.values()][:most]
    for k, (w, i) in enumerate(moving):
        for x, j in moving[k+1:]:
            seen = set(zip(column[i], column[j]))
            missing += [[(i, w, a), (j, x, b)] for a in sorted(set(column[i])) for b in sorted(set(column[j])) if (a, b) not in seen]
    if missing:
        rng.shuffle(missing)
        missing.sort(key=len)
        found = [r for r in attempt(Falsifier(prover, option.start, option.initial).visits, missing[:pairs], seconds) or [] if len(r) > 1][:80]
        runs = runs + (prolong(found*(1 + 80//max(8, len(found))), 16) or found)
    return runs + more(runs, 8, 12)


def explore(prover, engine, option, deadline, seed):
    """Facts for one way to begin."""
    sim, rng, first = prover.sim, engine.rng, option.first
    runs = sim.runs(option.start, option.initial, seed=seed, hold=option.hold)
    if prover.assumed and sum(map(len, runs)) < 800:
        runs += prover.guided(option.start, option.initial, rng)
    runs = reached(prover, option, runs, rng) if runs and (option.start or option.initial is not None) else runs
    runs = [r for r in runs if len(r) > first]
    if not runs:
        return None     # No run meets the assumptions, so every claim would be empty.
    share = lambda part: clock() + max(0, deadline-clock())*part
    miner = Miner(prover.c, sim, runs, first, option.start)
    miner.cuts = prover.cuts
    began = clock()
    queues = [(q, screen(sim, laws(q), runs, first)) for q in Finder(miner).find()]
    queues = [(q, rows) for q, rows in queues if len(rows) == len(laws(q))]
    deadline += clock() - began    # Looking for queues does not shorten the rest.
    asserted = miner.assertions() if option.start or option.initial is not None else []
    hints = [f for q, rows in queues for f in [*(x for x in rows if not x.step), *q["extra"]]]
    began = clock()
    guesses = prover.affordable(screen(sim, asserted + hints + miner.invariants(), runs, first))
    deadline += min(20, clock() - began)
    asserted = [f for f in guesses if f.rank == ASSERTED]
    entered = engine.entered(guesses, option, share(.25))
    invariant = engine.preserved(entered, share(.45))
    spread = attempt(widen, engine, miner, invariant, share(.3)) or []
    if spread:
        spread = engine.preserved(engine.entered(spread, option, share(.2)), share(.3), invariant)
        if spread:      # Some guesses only lacked these facts.
            invariant = union(invariant, spread)
            here = {id(f) for f in invariant}
            invariant = union(invariant, engine.preserved([f for f in entered if id(f) not in here], share(.3), invariant))
    goals, here = [f for f in entered if f.rank == ASSERTED], {id(f) for f in invariant}
    if clock() < deadline and (not invariant or any(id(f) not in here for f in goals)):
        known = {f.text for f in guesses}
        more = [f for f in attempt(miner.further) or [] if f.text not in known]
        more = engine.entered(prover.affordable(screen(sim, more, runs, first)), option, share(.15))
        rest = [f for f in goals if id(f) not in here]
        invariant = union(invariant, engine.preserved(rest + more, share(.45), invariant))
    if any(id(f) not in {id(x) for x in invariant} for f in goals) and len(goals) > 1:
        # People often write assertions that carry each other. Fewer guesses leave more time for each.
        invariant = union(invariant, engine.preserved(goals, share(.35)))
    # Registers that show the last sample agree with each other after one more step, whatever they held before.
    def lacking(*sets):
        here = {id(f) for facts in sets for f in facts}
        return [f for f in goals if id(f) not in here]
    deep = lacking(invariant) and attempt(prover.deepen, invariant, lacking(invariant), option.start, option.initial, 2,
                                          max(share(.3), clock()+3), first, option.hold) or []
    missing, end = lacking(invariant, deep), share(.5)
    for k, goal in enumerate(missing):
        left = end - clock()
        if left < 2:
            break
        if id(goal) in {id(f) for f in invariant}:
            continue
        atoms, full = miner.conditions_for(prover, [goal])
        more = attempt(prover.strengthen, engine, engine.related([goal], invariant), [goal], atoms, full, option,
                       clock() + max(2, left/(len(missing)-k)), rng)
        if more and any(f is goal for f in more):
            invariant = union(invariant, more)
    level, shallow = 1, [(invariant, 1)]
    if any(id(f) not in {id(x) for x in invariant} for f in deep):
        invariant, level = union(invariant, deep), 2
        shallow.append((invariant, level))
    for deeper in (3, 8):
        here = {id(f) for f in invariant}
        missing = [f for f in missing if id(f) not in here]
        if not missing or deadline-clock() < 4:
            break
        more = attempt(prover.deepen, invariant, missing, option.start, option.initial, deeper, share(.4), first, option.hold)
        if more is not None and len(more) > len(invariant):
            shallow.append((more, deeper))
            invariant, level = more, deeper
    held = []
    for q, rows in queues:
        while q and not prover.queue(rows, invariant, share(.3), rng):
            q = q.get("inner") or q["again"] and q["again"]()
            rows = laws(q) if q else []
        if q:
            held.append((q, rows))
    relations = prover.affordable(screen(sim, miner.visible() + miner.transitions(), runs, first), step=True)
    deadline = max(deadline, clock()+20)      # What each step does also needs its share after a long search.
    relations = engine.follow(relations, invariant, share(.8))
    invariant = prover.distinct(invariant, [], share(.5))
    relations = prover.distinct(relations, invariant, share(.9))
    result = Result(prover, option, invariant, relations)
    result.engine, result.queues, result.depth, result.shallow = engine, held, level, shallow[:-1]
    result.witness = max(map(len, runs))
    return result


WORK = 90000        # Longest proof about samples that the kernel should replay in one theorem.
PART = 240000       # The same for a part of the induction step that cannot be split.
ALL = 450000        # For all proofs together, about a minute and 2 GB in Lean.
SUITE = 1600000     # The same for a design with assertions.
STAGE = 100000      # Cost after which a part of the invariant stands on its own, 10 to 20 seconds in Lean.
GROUP = 48          # Facts about one or two samples in one theorem.


class Proof:
    """A solver's proof for Lean: the wires that it uses, its steps, and the keys of the premises that it needs.
    Work counts the clauses, the hints, and twice the literals of derived clauses."""
    def __init__(self, wires, steps, needs, clauses, work):
        self.wires, self.steps, self.needs, self.clauses, self.work = wires, steps, needs, clauses, work
        # Lean spends about three times as long on a clause of the circuit as on a unit of the rest.
        self.cost = 3*clauses + work - clauses//4

    def text(self, place=None):
        """The term for Lean. `place` gives the position of each premise, or the keys are the positions."""
        at = [place[key] for key in self.needs] if place else self.needs
        gaps = [n - m - 1 for m, n in zip([-1, *at], at)]
        return f"⟨{self.wires}, {gaps},\n  {self.steps}⟩"


def certify(p, k, given, goals, seconds, keys=None):
    """A proof that the given facts imply the goals."""
    parts, rows = p.cone([(f[1] if f[0] == "at" else None, f[-1]) for f in given + goals], k, MOST), []
    if parts is None:
        raise Limit("too much logic for one proof")
    clauses, _ = emit(k, p.jobs(parts) + [("given", f) for f in given] + [("goal", f) for f in goals], rows)
    model, steps = solve(clauses, seconds, proof=True)
    if model is not None:
        raise Unsupported("the facts do not follow from the premises")
    premises, less = range(len(given)), slim(p, k, parts, given, goals, steps, clauses, rows)
    if less:
        parts, premises, steps, clauses = less
    return Proof(uses(parts), lean_steps(steps, clauses), [keys[n] for n in premises] if keys else list(premises),
                 len(clauses), len(clauses)//4 + sum(len(h) + 2*len(c) for c, h in steps))


class Finisher:
    """Proofs of the beginning and of the step, in parts of the invariant.

    A fact whose proof is too hard or too long is dropped, and only parts that need it are proved again."""
    def __init__(self, result, deadline):
        self.r, self.p, self.deadline = result, result.prover, deadline
        self.engine = result.engine
        # Assertions come first. Neither the order nor the names of the theorems depend on the numbers of the wires.
        plain = lambda f: (f.rank != ASSERTED, len(f.text), f.text)
        self.groups = sorted((sorted(g.facts, key=plain) for g in self.engine.grouped(result.invariant)), key=lambda g: plain(g[0]))
        self.order = {id(f): n for n, f in enumerate(f for g in self.groups for f in g)}
        self.live = {id(f): f for g in self.groups for f in g}
        self.parts = []     # Rows of facts, base and step.

    def always(self, terms, k):
        return [(("always", f, n), ("at", f, t)) for f, n, t in self.p.around(terms, k)]

    def prove(self, group):
        r, p, left = self.r, self.p, lambda: max(1, min(60, self.deadline-clock()))
        pool = sorted(self.engine.related(group, list(self.live.values())), key=lambda f: self.order[id(f)])
        rows = [((k, id(f)), ("at", k, f.term)) for k in range(r.depth) for f in pool]
        goals = [(r.depth, f.term) for f in group]
        rows = self.always(goals + [(k, f.term) for f in pool for k in range(r.depth)], r.depth+1) + rows
        step = certify(p, r.depth+1, [x for _, x in rows], [("at", r.depth, f.term) for f in group], left(), [key for key, _ in rows])
        if step.work > (PART if len(group) == 1 else PART//3):      # Short ones need less memory at a time.
            raise Limit("too long")
        end = r.first + r.depth
        begin = p.opening(r.start, r.initial, group, r.depth, r.hold)
        rows = [(("begin", f, t), ("at", f, t)) for f, t in begin]
        rows += self.always(begin + [(k, f.term) for k in range(r.first, end) for f in group], end)
        base = certify(p, end, [x for _, x in rows], [("at", k, f.term) for k in range(r.first, end) for f in group], left(), [key for key, _ in rows])
        if base.work > 4*WORK:
            raise Limit("too long")
        return [group, base, step]

    def drop(self, facts):
        """Take facts away. Returns the groups that need a new proof."""
        gone, again = {id(f) for f in facts}, []
        for i in gone:
            self.live.pop(i, None)
        for part in list(self.parts):
            group, _, step = part
            if any(id(f) in gone for f in group) or any(key[1] in gone for key in step.needs if key[0] != "always"):
                self.parts.remove(part)
                again.append([f for f in group if id(f) not in gone])
        return again

    def staged(self):
        """The parts in stages, cheap ones first. Each stage and those before it are an invariant without
        the later ones, so what Lean has finished is worth something when its time is up."""
        owner = {id(f): n for n, part in enumerate(self.parts) for f in part[0]}
        needs = [{owner[key[1]] for key in part[2].needs if key[0] != "always"} for part in self.parts]
        cost = [part[1].cost + part[2].cost for part in self.parts]
        def closed(n):
            out, todo = set(), [n]
            while todo:
                k = todo.pop()
                if k not in out:
                    out.add(k)
                    todo += needs[k] - out
            return out
        whole, stages, done, new = [closed(n) for n in range(len(self.parts))], [], set(), set()
        while len(done) + len(new) < len(self.parts):
            rest = (n for n in range(len(self.parts)) if n not in done and n not in new)
            new |= min((whole[n] - done - new for n in rest), key=lambda c: (sum(cost[k] for k in c), min(c)))
            if sum(cost[k] for k in new) >= STAGE or len(done) + len(new) == len(self.parts):
                stages.append([self.parts[k] for k in sorted(new)])
                done, new = done | new, set()
        return stages

    def ordered(self, stages):
        """The same parts, with premises in the order of the stages. A proof that has them in another order is made again."""
        at = {id(f): n for n, f in enumerate(f for stage in stages for part in stage for f in part[0])}
        place, depth = lambda key: (0, *key[1:]) if key[0] == "always" else (1, key[0], at[key[1]]), self.r.depth
        def again(part):
            group, base, step = part
            keys = sorted(step.needs, key=place)
            if keys == list(step.needs):
                return part
            rows = [("at", key[1], self.p.assumed[key[2]]) if key[0] == "always" else ("at", key[0], self.live[key[1]].term) for key in keys]
            return [group, base, certify(self.p, depth+1, rows, [("at", depth, f.term) for f in group], 60, keys)]
        return [[again(part) for part in stage] for stage in stages]

    def run(self, total):
        todo = deque(self.groups)
        while True:
            while todo:
                group = [f for f in todo.popleft() if id(f) in self.live]
                if not group:
                    continue
                try:
                    if self.deadline < clock():
                        raise Limit("no time")
                    self.parts.append(self.prove(group))
                except (Limit, Unsupported):
                    if len(group) > 1 and self.deadline > clock():
                        todo += [group[:len(group)//2], group[len(group)//2:]]
                    else:
                        todo += self.drop(group)
            work = lambda part: part[1].work + part[2].work
            if sum(map(work, self.parts)) <= total:
                break
            rest = [part for part in self.parts if not any(f.rank == ASSERTED for f in part[0])] or self.parts
            todo += self.drop(max(rest, key=lambda part: work(part)/len(part[0]))[0])
        self.parts.sort(key=lambda part: self.order[id(part[0][0])])
        stages = self.staged()
        if len(stages) > 1:
            try:
                stages = self.ordered(stages)
            except (Limit, Unsupported):
                stages = [self.parts]
        self.parts = [part for stage in stages for part in stage]
        self.r.parts = [part[0] for part in self.parts]
        self.r.stages = [len(stage) for stage in stages]
        self.r.invariant = [f for group in self.r.parts for f in group]
        return {f"{name}_{n}": part[k] for n, part in enumerate(self.parts) for k, name in ((1, "base"), (2, "step"))}


def layout(result, most=None):
    """Positions of the premises in Claim.base and Claim.step, by their keys, for the first `most` facts of the invariant."""
    p, n, invariant, first = result.prover, len(result.prover.assumed), result.invariant[:most], result.first
    m, begin = len(invariant), p.opening(result.start, result.initial, result.invariant, result.depth, result.hold)
    base = {("begin", f, t): k for k, (f, t) in enumerate(begin)}
    base.update({("always", f, k): len(begin) + f*n + k for f in range(first+result.depth) for k in range(n)})
    step = {("always", f, k): f*n + k for f in range(result.depth+1) for k in range(n)}
    step.update({(k, id(f)): (result.depth+1)*n + k*m + j for k in range(result.depth) for j, f in enumerate(invariant)})
    return base, step


def finish(result, seconds=60):
    """Proofs of the start, the step and the groups of relations. Facts whose proof
    would be too long for the kernel are dropped from the result."""
    p, deadline, done, before = result.prover, clock() + seconds, {}, len(result.invariant)
    engine = result.engine = result.engine or Engine(p, random.Random(1))
    total = SUITE if any(f.rank == ASSERTED for f in result.invariant) else ALL
    if result.invariant:
        asserted, best = lambda facts: sum(f.rank == ASSERTED for f in facts), None
        for facts, depth in [(result.invariant, result.depth), *reversed(result.shallow)]:
            # The proof over fewer cycles is shorter, and may keep more.
            if best and asserted(facts) <= asserted(best[0]):
                continue
            result.invariant, result.depth = facts, depth
            done = Finisher(result, clock() + seconds*.6).run(total*3//4)
            if best is None or asserted(result.invariant) > asserted(best[0]):
                best = result.invariant, result.depth, result.parts, result.stages, done
        result.invariant, result.depth, result.parts, result.stages, done = best
    deadline = max(deadline, clock() + seconds*.3)
    if len(result.invariant) != before:
        result.relations = engine.follow(result.relations, result.invariant, deadline)
    n, m = len(p.assumed), len(result.invariant)
    place = {id(f): j for j, f in enumerate(result.invariant)}
    def proofs(groups, room, whole=False):
        """The groups that have a proof, split where it is too long. All or nothing if `whole`."""
        out = []
        while groups:
            group = groups.pop(0)
            goals = [("over", f.term) if f.step else ("at", 0, f.term) for f in group]
            # The premises are all assumptions and invariants of both samples. Only related ones go to the solver.
            state = set().union(*(engine.reached(f)[1] for f in group))
            useful = engine.useful(state, result.invariant)
            rows = [(k*(n+m) + j, ("at", k, t)) for k, j, t in p.around([*[(None if f.step else 0, f.term) for f in group], *((k, f.term) for k, f in useful)], 2)]
            rows += [(k*(n+m) + n + place[id(f)], ("at", k, f.term)) for k, f in useful]
            rows.sort(key=lambda x: x[0])
            try:
                proof = certify(p, 2, [x for _, x in rows], goals, max(1, min(20, deadline-clock())), [key for key, _ in rows])
            except (Limit, Unsupported):
                proof = None
            if proof is not None and proof.work <= room:
                out.append((group, proof))
            elif len(group) > 1 and clock() < deadline:
                groups[:0] = [group[:len(group)//2], group[len(group)//2:]]
            elif whole:
                return None
        return out
    queues, result.queues = result.queues, []
    for q, rows in queues:
        proved = proofs([rows], WORK, True)
        if proved and sum(proof.work for _, proof in proved) <= total//2:
            q["groups"] = [group for group, _ in proved]
            for k, (_, proof) in enumerate(proved):
                done[f"queue_{len(result.queues)}_{k}"] = proof
            result.queues.append((q, rows))
    found, left = [], total - sum(proof.work for proof in done.values())
    for group, proof in proofs([group for group, _ in engine.together(result.relations, GROUP)], WORK):
        if proof.work <= left:
            found.append((group, proof))
            left -= proof.work
    result.groups = [group for group, _ in found]
    done.update((f"links_{n}", proof) for n, (_, proof) in enumerate(found))
    result.relations = [f for g in result.groups for f in g]
    return done


def reset_facts(prover, reset):
    """The start condition and the register values one cycle later, as terms."""
    begin = [wire(1, i) if v else no(wire(1, i)) for i, v in reset["start"]]
    widths = dict(prover.sim.registers)
    return begin, [eq(wire(widths[i], i), const(widths[i], v)) for i, v in reset["values"].items()]


def lean_reset(prover, reset, said, seconds=30, name="reset"):
    """A theorem for all registers that a reset sets to constants, from any state."""
    begin, values = reset_facts(prover, reset)
    proof = certify(prover, 2, [("at", 0, t) for t in begin], [("at", 1, t) for t in values], seconds)
    if proof.work > 4*WORK:
        raise Unsupported("the proof of the reset is too long")
    lo, top = min([*prover.gates, *prover.outputs]), min(prover.outputs)
    names = [f"{name}_shape", f"{name}_given", f"{name}_after"]
    return "\n".join([
        comment(said), f"def {name}_when : List (Expr 1) := {listed(map(term, begin))}",
        f"def {name}_values : List (Expr 1) := {listed(map(term, values))}",
        f"def {name}_proof : Proof := {proof.text()}",
        f"theorem {name}_shape : shaped design {lo} {top} = true := by decide +kernel",
        f"theorem {name}_given : check design {name}_proof ({name}_when.map (.at 0)) ({name}_values.map (.at 1)) = true := by decide +kernel",
        f"theorem {name}_after (s : Env) (u : Nat → Env) (t : Nat) (h : ∀ e ∈ {name}_when, e.eval (trace design s u t) = 1) :",
        f"    ∀ e ∈ {name}_values, e.eval (trace design s u (t+1)) = 1 := after {name}_shape {name}_given s u t h",
        *(f"#print axioms {n}" for n in names)]) + "\n", names


def renamed(t, table, step):
    """A term with other wire numbers. KeyError if a wire has no counterpart."""
    if t[0] == "input":
        return ("input", t[1], 2*table[t[2]//2] + t[2] % 2 if step else table[t[2]])
    if t[0] == "lit":
        return t
    return tuple(renamed(x, table, step) if type(x) is tuple else x for x in t)


def wires(circuit):
    """Wire numbers by kind and name."""
    out = {}
    for bank in ("inputs", "registers", "choices", "events", "outputs"):
        for r in circuit.info[bank]:
            out.setdefault((bank, r["name"], r["width"]), r["id"])
    widths = {i: e.w for i, e in circuit.bindings["gates"]}
    for i, name in named_wires(circuit).items():
        out[("named", name, widths[i])] = i
    return out


def transfer(result, circuit):
    """The same facts about a changed circuit, matched by names, or None."""
    theirs = wires(circuit)
    table = {i: theirs[key] for key, i in wires(result.prover.c).items() if key in theirs}
    prover = Prover(circuit)
    try:
        facts = [[Fact(renamed(f.term, table, f.step), f.text, f.step) for f in group]
                 for group in (result.invariant, result.links)]
        start = tuple((table[i], v) for i, v in result.start)
        initial = result.initial and {table[i]: v for i, v in initial_values(result.prover.c).items()}
    except KeyError:
        return None
    if initial:
        declared = initial_values(circuit)
        initial = {i: declared.get(i, v) for i, v in initial.items()}
    moved = Result(prover, result.option._replace(start=start, initial=initial), *facts)
    moved.depth = result.depth
    return moved


def refuted(result, seed=7):
    """A random run on which some fact fails."""
    sim = result.prover.sim
    judge = Judge(sim, result.invariant + result.links)
    for r in sim.runs(result.start, result.initial, seed=seed, hold=result.hold):
        for k in range(result.first, len(r)):
            if judge.one(r[k]) or k+1 < len(r) and judge.two(r[k], r[k+1]):
                return True
    return False


def broken(result, seconds=20):
    """Whether the solver finds a gap in the same proof on this circuit."""
    p, first, depth = result.prover, result.first, result.depth
    always = lambda k: [(("a", f, n), f, t) for f in range(k) for n, t in enumerate(p.assumed)]
    begin = [(("b", n), f, t) for n, (f, t) in enumerate(p.opening(result.start, result.initial, result.invariant, depth, result.hold))]
    j = lambda frames, tag: [((tag, k, n), k, f.term) for k in frames for n, f in enumerate(result.invariant)]
    parts = []
    if result.invariant:
        parts.append((first+depth, begin + always(first+depth), j(range(first, first+depth), "goal")))
        parts.append((depth+1, always(depth+1) + j(range(depth), "j"), j([depth], "goal")))
    if result.relations:
        parts.append((2, always(2) + j((0, 1), "j"),
                      [(("goal", n), None if f.step else 0, f.term) for n, f in enumerate(result.relations)]))
    for k, given, goals in parts:
        clauses, variables, _, lits = p.encode(given + goals, k)
        if p.ask(clauses, variables, [lits[key] for key, _, _ in given], [lits[key] ^ 1 for key, _, _ in goals], seconds):
            return True
    return False


def observable(circuit, changed, start, initial, seed=11):
    """Whether some random run shows a difference on an output other than an assertion."""
    a, b = Simulator(circuit), Simulator(changed)
    mine, theirs = wires(circuit), wires(changed)
    back = {i: mine[key] for key, i in theirs.items() if key in mine}
    checks = {x["output"] for x in circuit.info["checks"]}
    outputs = [(a.place[i], b.place[theirs[key]]) for key, i in mine.items()
               if key[0] == "outputs" and key in theirs and key[1] not in checks]
    where = lambda i: a.place.get(back.get(i))
    registers, inputs = [where(i) for i, _ in b.registers], [where(i) for i, _ in b.inputs]
    for r in a.runs(start, initial, seed=seed):
        state = tuple(0 if k is None else r[0][k] for k in registers)
        for v in r:
            view, state = b.cycle(state, tuple(0 if k is None else v[k] for k in inputs))
            if any(v[x] != view[y] for x, y in outputs):
                return True
    return False


def term(t):
    """Print a tuple term in the syntax of Verilog2Lean.Circuit.Expr."""
    tag, w = t[0], t[1]
    if tag == "input":
        return f"(.input {t[2]} : Expr {w})"
    if tag == "lit":
        return f"(.lit ({numeral(t[2])}#{w}) : Expr {w})"
    if tag == "slice":
        return f"(.slice {t[2]} {term(t[3])} : Expr {w})"
    if tag in ("zext", "sext"):
        return f"(.{tag} {term(t[2])} : Expr {w})"
    if tag == "cat":
        return f"(.cat (m := {t[2][1]}) (n := {t[3][1]}) {term(t[2])} {term(t[3])})"
    if tag == "inv":
        return f"(.inv {term(t[2])})"
    if tag == "mux":
        return f"(.mux {term(t[2])} {term(t[3])} {term(t[4])})"
    return f"(.{tag} .{t[2]} {term(t[3])} {term(t[4])})"


def follows(prover, facts, claim):
    """Whether facts about one sample imply another, without the circuit."""
    left = [f for f in facts if not f.step]
    keep = prover.distinct([Fact(claim, "", rank=0)], left, clock()+5) if left else [claim]
    return not keep


def listed(items, indent="    "):
    return "[" + (",\n" + indent).join(items) + "]"


def uses(parts):
    numbers = lambda xs: "[" + ", ".join(map(str, xs)) + "]"
    rows = []
    for p in parts:
        free = "[" + ", ".join(f"({w}, {i})" for i, w in p["free"]) + "]"
        rows.append(f"⟨{free}, {numbers(p['gates'])}, {numbers(p['outputs'])}, {numbers(p['next'])}⟩")
    return listed(rows)


def comment(text):
    return "/-- " + text.replace("-/", "- /").replace("/-", "/ -") + " -/"


def lean(result, done, name="behaviour"):
    """Lean text for the proved facts, the names of its theorems, and one row for each fact. The text has two parts:
    the invariant and the queues, then facts about one or two samples, which no other theorem needs."""
    p, c = result.prover, result.prover.c
    lo = min([*p.gates, *p.outputs])
    top = min(p.outputs)
    label = {r["id"]: r["name"] for k in ("inputs", "events") for r in c.info[k]}
    if result.start:
        premise = " and ".join(f"{label.get(i, i)} = {v}" for i, v in result.start) + \
            (" at the first sample" if result.hold == 1 else f" at the first {result.hold} samples")
    elif result.initial:
        premise = "the registers hold their declared initial values at the first sample"
    else:
        premise = "none"
    if p.assumed:
        premise += (f", and the assumptions in the source hold at every sample"
                    f" (a random run of {result.witness} samples meets them)")
    begin = p.beginning(result.start, result.initial, result.invariant, result.depth) if result.invariant else []
    if result.invariant and result.first > result.hold or not result.start and result.initial is None and result.invariant:
        premise = f"{premise if result.start else 'any state'}, from {result.first} sample{'s' if result.first > 1 else ''} later on"
    out, names, rows = [], [], []
    def theorem(n, *lines):
        """Each theorem comes with its audit, so that the output shows how far Lean came."""
        out.extend([*lines, f"#print axioms {n}"])
        names.append(n)
    theorem(f"{name}_shape", f"theorem {name}_shape : shaped design {lo} {top} = true := by decide +kernel")
    def head(claim, parts):
        return [f"def {claim} : Claim where", f"  always := {listed(map(term, p.assumed))}", f"  start := {listed(map(term, begin))}",
                f"  hold := {result.hold}", f"  first := {result.first if result.invariant else 0}", f"  invariant := {parts}"]
    context = f"(s : Env) (u : Nat → Env) (h : {name}.Assumed design s u) (t : Nat)"
    late = f" (late : {name}.first ≤ t)" if result.invariant else ""
    if not result.invariant:
        out += head(name, "[]")
    stages, start, said = result.stages or [len(result.parts)], 0, 0
    for stage, size in enumerate(stages if result.invariant else []):
        last, claim = stage == len(stages)-1, name if stage == len(stages)-1 else f"{name}_stage_{stage}"
        numbers, before = range(start, start+size), f"{name}_stage_{stage-1}"
        start += size
        out += [f"def {name}_part_{n} : List (Expr 1) := {listed([term(f.term) for f in result.parts[n]])}" for n in numbers]
        mine = " ++ ".join(f"{name}_part_{n}" for n in numbers)
        out += [f"def {claim} : Claim := {before}.more ({mine})"] if stage else head(claim, mine)
        count = said + sum(len(result.parts[n]) for n in numbers)
        for kind, whole, one, place in zip(("base", "step"), ("Begun", "Kept"), ("begun", "kept"), layout(result, count)):
            for n in numbers:
                theorem(f"{name}_{kind}_{n}", f"def {name}_{kind}_{n}_proof : Proof := {done[f'{kind}_{n}'].text(place)}",
                        f"theorem {name}_{kind}_{n} : {claim}.{kind} design {result.depth} {name}_{kind}_{n}_proof {name}_part_{n} = true := by decide +kernel")
            each = [f"(Claim.{one} {name}_shape {name}_{kind}_{n})" for n in numbers]
            new = functools.reduce(lambda a, b: f"({a}.append {b})", each)
            proof = f"Claim.{whole}.append (Claim.{whole}.more ({mine}) {before}_{kind}) {new}" if stage else new
            theorem(f"{claim}_{kind}", f"theorem {claim}_{kind} : {claim}.{whole} design {result.depth} {claim}.invariant := {proof}")
        mine = context.replace(f"{name}.", f"{claim}.") + late.replace(f"{name}.", f"{claim}.")
        for j, n in enumerate(numbers):     # A fact is found much faster in its part than in a long invariant.
            member = "m" if not j else "(List.mem_append_right _ m)"
            for _ in range(size-1-j):
                member = f"(List.mem_append_left _ {member})"
            member = f"(List.mem_append_right _ {member})" if stage else member
            whole = f"{name}_part_{n}_holds"
            theorem(whole, f"theorem {whole} {mine} : ∀ e ∈ {name}_part_{n}, e.eval (trace design s u t) = 1 :=",
                    f"  fun e m => Claim.holds {claim}_base {claim}_step s u h t late e {member}")
            for k, f in enumerate(result.parts[n]):
                theorem(f"{name}_{said+k}", comment(f.text), f"theorem {name}_{said+k} {mine} :",
                        f"    ({term(f.term)} : Expr 1).eval (trace design s u t) = 1 :=",
                        f"  {whole} s u h t late _ (List.mem_of_getElem? (i := {k}) rfl)")
                rows.append(dict(claim=names[-1], fact=f.text, premise=premise, kind="invariant"))
            said += len(result.parts[n])
    held = []
    for n, (q, _) in enumerate(result.queues):
        out += [f"def {name}_{part}_proof : Proof := {proof.text()}" for part, proof in done.items() if part.startswith(f"queue_{n}_")]
        text, mine = lean_queue(name, n, q, f"{context} (late : {name}.first ≤ t)", bool(result.invariant))
        out += text + [f"#print axioms {x}" for x in mine]
        names += mine
        held.append(dict(claim=mine[-2], fact=q["text"], premise=premise, kind="queue"))
    core, out, count = out, [], 0
    for n, group in enumerate(result.groups):
        facts = [f"(.over {term(f.term)})" if f.step else f"(.at 0 {term(f.term)})" for f in group]
        links = f"{name}_links_{n}"
        theorem(f"{links}_given", f"def {links}_proof : Proof := {done[f'links_{n}'].text()}", f"def {links} : List Fact :=\n  {listed(facts)}",
                f"theorem {links}_given : {name}.gives design {links}_proof {links} = true := by decide +kernel")
        for k, (f, text) in enumerate(zip(group, facts)):
            proof = f"Claim.link {k} rfl {name}_shape {name}_base {name}_step {links}_given s u h t late" if result.invariant else \
                f"Claim.free {k} rfl {name}_shape rfl {links}_given s u h t"
            theorem(f"{name}_fact_{count}", comment(f.text), f"theorem {name}_fact_{count} {context}{late} :",
                    f"    ({text} : Fact).Holds 2 (from_ design s u t) :=", f"  {proof}")
            rows.append(dict(claim=names[-1], fact=f.text, premise=premise, kind="step" if f.step else "sample"))
            count += 1
    return ["\n".join(core) + "\n", "\n".join(out) + "\n"], names, rows + held


def lean_queue(name, n, q, context, late=True):
    """The laws of a queue at every cycle, and what follows for any number of cycles."""
    mine = f"{name}_queue_{n}"
    widths = " ".join(str(q[key][1]) for key in ("out", "count", "front"))
    out = [comment(q["text"]), f"def {mine} : Verilog2Lean.Queue.Queue {widths} where"]
    out += [f"  {key} := {term(q[key])}" for key in ("live", "count", "front", "put", "take", "data", "out")]
    out += [f"  ring := {str(q['ring']).lower()}", f"  delay := {q['delay']}", f"  cells := {listed(map(term, q['cells']))}"]
    names, given = [], []
    for k, group in enumerate(q["groups"]):
        facts = [f"(.over {term(f.term)})" if f.step else f"(.at 0 {term(f.term)})" for f in group]
        out += [f"def {mine}_{k} : List Fact :=\n  {listed(facts)}",
                f"theorem {mine}_{k}_given : {name}.gives design {mine}_{k}_proof {mine}_{k} = true := by decide +kernel"]
        names.append(f"{mine}_{k}_given")
        given.append(f"Claim.follows {name}_shape {name}_base {name}_step {mine}_{k}_given s u h t late" if late else
                     f"Claim.frees {name}_shape rfl {mine}_{k}_given s u h t")
    whole, proof = f"{mine}_{len(given)-1}", given[-1]
    for k in range(len(given)-2, -1, -1):
        whole, proof = f"({mine}_{k} ++ {whole})", f"(List.forall_mem_append.mpr ⟨{given[k]}, {proof}⟩)"
    size = f"(by decide) (by decide)"
    where = context.replace("(t : Nat)", "").replace(f"(late : {name}.first ≤ t)", "").strip()
    out += [f"theorem {mine}_same : {mine}.laws = {whole} := by with_unfolding_all rfl",
            f"theorem {mine}_laws {where} :",
            f"    ∀ t, {name}.first ≤ t → ∀ f ∈ {mine}.laws, f.Holds 2 (from_ design s u t) :=",
            f"  fun t {'late' if late else '_'} f m => {proof} f ({mine}_same ▸ m)",
            "/-- The words that left in k samples, and those inside, are those inside at first and those that entered. -/",
            f"theorem {mine}_order {context} (k : Nat)",
            f"    (live : ∀ i, i < k → {mine}.live.eval (trace design s u (t+i)) = 1) :",
            f"    {mine}.left (from_ design s u t) k ++ {mine}.words (trace design s u (t+k)) =",
            f"      {mine}.words (trace design s u t) ++ {mine}.entered (from_ design s u t) k :=",
            f"  {mine}.sound {size} s u ({mine}_laws s u h) t late k live",
            "/-- The same from an empty queue, after a sample in which it did not run. -/",
            f"theorem {mine}_fresh {context}",
            f"    (stopped : {mine}.live.eval (trace design s u t) ≠ 1) (k : Nat)",
            f"    (live : ∀ i, i < k → {mine}.live.eval (trace design s u (t+1+i)) = 1) :",
            f"    {mine}.left (from_ design s u (t+1)) k ++ {mine}.words (trace design s u (t+1+k)) =",
            f"      {mine}.entered (from_ design s u (t+1)) k :=",
            f"  {mine}.fresh {size} s u ({mine}_laws s u h) t late stopped k live"]
    return out, names + [f"{mine}_same", f"{mine}_laws", f"{mine}_order", f"{mine}_fresh"]
