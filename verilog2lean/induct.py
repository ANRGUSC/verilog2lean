"""Prove facts about every cycle by induction, with a SAT solver and Lean.

The search starts from many guesses (mine.py) and drops every guess that the
solver refutes, until the rest holds after a reset and is preserved by each
clock edge. The solver's final proofs are then replayed by Lean's kernel, which
rebuilds all clauses from the circuit itself (Verilog2Lean/Induct.lean)."""
import random
import time

from .blast import Blaster, emit, lookup
from .expr import Unsupported, numeral
from .mine import implies, ASSERTED, Fact, Miner, const, eq, no, shifted, wire
from .queues import Finder, laws
from .refute import Clauses, Limit, SPARE, lean_steps, solve
from .slim import slim
from .simulate import Coder, HELPERS, Simulator, named_wires
from .sweep import settled

WEIGHT = 9000       # Most gates behind one guess.
TOTAL = 40000       # Most gates in one solver call.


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


def weight(t):
    """About the number of gates that a term needs."""
    if t[0] in ("input", "lit"):
        return 0
    n = sum(weight(x) for x in t if type(x) is tuple)
    if t[0] == "mux":
        return n + t[1]
    if t[0] == "cmp":
        return n + 2*t[3][1]
    if t[0] != "bin":
        return n
    op, w = t[2], t[1]
    if op in ("shl", "lshr", "ashr"):
        return n + w*reach(t[4])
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
        parts = self.cone(roots, k)
        b, o, table = Blaster(), SPARE+1, {}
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

    def sample(self, table, model, k, f, rng):
        """State and inputs of one sample in a solver model. Bits without a variable are random."""
        def value(i, w):
            word = table.get(k*i+f)
            if word is None:
                return rng.getrandbits(w)
            v = 0
            for j, l in enumerate(word):
                v |= int(l == 65 or l > 65 and model[l >> 1] != (l & 1)) << j
            return v
        return (tuple(value(i, w) for i, w in self.sim.registers), tuple(value(i, w) for i, w in self.sim.inputs))

    def ask(self, clauses, variables, units, goal, seconds=20):
        self.calls += 1
        return solve(clauses, seconds, variables=variables, more=[*((u,) for u in units), tuple(goal)])[0]

    @staticmethod
    def true(model, l):
        return l == 65 or l > 65 and model[l >> 1] != (l & 1)

    def reachable(self, facts, deadline, rng):
        """Drop guesses until the rest is preserved by every edge."""
        live = list(facts)
        if not live:
            return []
        a = [((n, 0), 0, f.term) for n, f in enumerate(live)] + [((n, 1), 1, f.term) for n, f in enumerate(live)]
        a += [(("assume", f, n), f, t) for f in (0, 1) for n, t in enumerate(self.assumed)]
        clauses, variables, table, lits = self.encode(a, 2)
        fixed = [l for key, l in lits.items() if key[0] == "assume"]
        index = {id(f): n for n, f in enumerate(live)}
        while live:
            if time.monotonic() > deadline:
                return None
            model = self.ask(clauses, variables, fixed + [lits[index[id(f)], 0] for f in live],
                             [lits[index[id(f)], 1] ^ 1 for f in live], min(20, deadline-time.monotonic()+1))
            if model is None:
                return live
            bad = {id(f) for f in live if not self.true(model, lits[index[id(f)], 1])}
            bad |= self.replay(live, table, model, 2, rng, bad)
            live = [f for f in live if id(f) not in bad]
        return live

    def guided(self, start, initial, rng, count=8, length=40, seconds=8):
        """Runs that meet assumptions which random inputs hardly ever meet. The solver
        completes random suggestions for the inputs to a sample that is allowed."""
        deadline, sim, out = time.monotonic() + seconds, self.sim, []
        begin = self.beginning(start, initial, [])
        a = [(("assume", n), 0, t) for n, t in enumerate(self.assumed)] + [(("begin", n), 0, t) for n, t in enumerate(begin)]
        clauses, variables, table, lits = self.encode(a, 1)
        must = [l for key, l in lits.items() if key[0] == "assume"]
        def bits(wires, values):
            return [l ^ 1 ^ (v >> j & 1) for (i, _), v in zip(wires, values) for j, l in enumerate(table.get(i, ()))]
        def complete(units, wish):
            for share in (1, .7, .4, 0):
                some = [l for l in wish if rng.random() < share]
                if time.monotonic() > deadline:
                    return None
                model = self.ask(clauses, variables, units + some, [65], 5)
                if model is not None:
                    return model
            return None
        sim.runs(start, initial, count=0)    # Prepare the pools of likely words.
        while len(out) < count and time.monotonic() < deadline:
            run, state = [], None
            for t in range(length):
                u = tuple(sim.word(rng, w, state, i) if w > 1 else int(rng.random() < .5) for i, w in sim.inputs)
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
                    u = tuple(dict(start).get(i, v) for (i, _), v in zip(sim.inputs, u))
                view, after = sim.cycle(state, u)
                if not self.assumptions(view):
                    break
                run.append(view)
                state = after
            if len(run) > 1:
                out.append(run)
            elif not run:
                break
        return out

    def extend(self, invariant, rest, deadline, rng, size=8):
        """Add facts in small groups to a proved set, so that a hard one costs only its own group."""
        rest = sorted(rest, key=lambda f: (f.rank != ASSERTED, weight(f.term), len(f.text)))
        groups = [rest[k:k+size] for k in range(0, len(rest), size)]
        while groups and deadline-time.monotonic() > 1:
            group = groups.pop(0)
            more = attempt(self.reachable, invariant+group, min(deadline, time.monotonic()+5), rng)
            if more is not None:
                # The new facts may lean on each other, and the old ones stay inductive without them.
                invariant = more
            elif len(group) > 1 and group[0].rank == ASSERTED:
                groups += [group[:len(group)//2], group[len(group)//2:]]
        return invariant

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

    def replay(self, live, table, model, k, rng, bad):
        """Follow a counterexample and its variants in the simulator, which often refutes more guesses."""
        out, judge, tried = set(bad), Judge(self.sim, live), 0
        for state, u, w in self.variants(table, model, k, rng, 150):
            view, after = self.sim.cycle(state, u)
            if not self.assumptions(view):
                continue
            # The premise is that all remaining guesses hold in the first sample.
            if any(id(f) not in out for f in judge.one(view)):
                continue
            tried += 1
            view, after = self.sim.cycle(after, w)
            if not self.assumptions(view):
                continue
            out |= {id(f) for f in judge.one(view)}
            if tried < 8:
                for view in self.sim.follow(after, rng, 12):
                    out |= {id(f) for f in judge.one(view)}
        return out

    def entered(self, facts, start, initial, deadline, rng):
        """Drop guesses that fail at the first claimed sample."""
        live, k = list(facts), 1 if initial is not None else 2
        begin = self.beginning(start, initial, facts)
        a = [(n, k-1, f.term) for n, f in enumerate(live)] + [(("begin", n), 0, t) for n, t in enumerate(begin)]
        a += [(("assume", f, n), f, t) for f in range(k) for n, t in enumerate(self.assumed)]
        if not live:
            return []
        clauses, variables, table, lits = self.encode(a, k)
        fixed = [l for key, l in lits.items() if type(key) is tuple]
        index = {id(f): n for n, f in enumerate(live)}
        starts = Judge(self.sim, [Fact(t, "") for t in begin])
        while live:
            if time.monotonic() > deadline:
                return None
            model = self.ask(clauses, variables, fixed, [lits[index[id(f)]] ^ 1 for f in live])
            if model is None:
                return live
            bad, judge = {id(f) for f in live if not self.true(model, lits[index[id(f)]])}, Judge(self.sim, live)
            for state, u, w in self.variants(table, model, k, rng, 150):
                if initial is None:
                    u = tuple(dict(start).get(i, v) for (i, _), v in zip(self.sim.inputs, u))
                else:
                    state = tuple(initial.get(i, v) for (i, _), v in zip(self.sim.registers, state))
                view, after = self.sim.cycle(state, u)
                if not self.assumptions(view) or starts.one(view):
                    continue
                if k == 2:
                    view, _ = self.sim.cycle(after, w)
                    if not self.assumptions(view):
                        continue
                bad |= {id(f) for f in judge.one(view)}
            live = [f for f in live if id(f) not in bad]
        return live

    def deepen(self, proved, open_, start, initial, depth, deadline):
        """Facts that hold in the next cycle if all hold in several cycles in a row, and that
        hold in as many cycles from the start. Returns the largest such set that it finds."""
        live, first = [*proved, *open_], 0 if initial is not None else 1
        if self.cone([(depth, f.term) for f in live], depth+1, 4*TOTAL) is None:
            return None
        index = {id(f): n for n, f in enumerate(live)}
        def system(k, begin=()):
            a = [((n, f), f, g.term) for n, g in enumerate(live) for f in range(k)]
            a += [(("begin", n), 0, t) for n, t in enumerate(begin)]
            a += [(("assume", f, n), f, t) for f in range(k) for n, t in enumerate(self.assumed)]
            return self.encode(a, k)
        step, base = system(depth+1), system(first+depth, self.beginning(start, initial, live, depth))
        fixed = [[l for key, l in x[3].items() if type(key[0]) is str] for x in (step, base)]
        stable = 0
        while live and stable < 2:
            left = deadline - time.monotonic()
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

    def strengthen(self, invariant, goals, atoms, full, start, initial, deadline, rng, rounds=400):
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
        a += [(("assume", f, n), f, t) for f in (0, 1) for n, t in enumerate(self.assumed)]
        clauses, top, _, lits = self.encode(a, 2)
        clauses += [(l,) for key, l in lits.items() if key[0] == "assume"]
        at = [[lits["atom", f, n] for n in range(len(atoms))] for f in (0, 1)]
        live = {n: (lits[n, 0], lits[n, 1]) for n in range(len(base))}      # Literals before and after the step.
        lemmas, dead, known = {}, set(), {}
        closed = False
        for turn in range(rounds):
            if time.monotonic() > deadline:
                break
            units = [x for x, _ in live.values()]
            # Without an answer in time the whole attempt ends, by Limit.
            model = self.ask(clauses, top, units, [y ^ 1 for _, y in live.values()], max(1, deadline-time.monotonic()))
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
        facts = attempt(self.entered, facts, start, initial, deadline + 5, rng)
        return facts and attempt(self.reachable, facts, deadline + 10, rng)

    def consequences(self, facts, invariant, deadline, rng):
        """Drop guesses about one or two samples that do not follow from the invariant.

        Works on groups of guesses, so that a hard one costs only its own group."""
        done, todo = [], [facts[k:k+GROUP] for k in range(0, len(facts), GROUP)]
        given = Judge(self.sim, invariant)
        while todo:
            group = todo.pop(0)
            left = deadline - time.monotonic()
            if left < .5:
                break
            try:
                result = self.implied(group, invariant, given, time.monotonic() + left/(len(todo)+1)*(1.5 if todo else 1), rng)
            except Limit:
                result = None
            if result is not None:
                done += result
            elif len(group) > 6:
                todo += [group[:len(group)//2], group[len(group)//2:]]
        return done

    def implied(self, facts, invariant, given, deadline, rng):
        live = list(facts)
        a = [((n,), None if f.step else 0, f.term) for n, f in enumerate(live)]
        a += [(("given", f, n), f, g.term) for f in (0, 1) for n, g in enumerate(invariant)]
        a += [(("assume", f, n), f, t) for f in (0, 1) for n, t in enumerate(self.assumed)]
        clauses, variables, table, lits = self.encode(a, 2)
        fixed = [l for key, l in lits.items() if len(key) == 3]
        index = {id(f): n for n, f in enumerate(live)}
        while live:
            left = deadline - time.monotonic()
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
            if kept is None and len(group) > 1 and time.monotonic() < deadline:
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
            if time.monotonic() > deadline:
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

    def settling(self, reset):
        """The values that a reset gives, without registers whose logic is too large for a proof."""
        begin, values = reset_facts(self, reset)
        keep = [(i, t) for i, t in zip(reset["values"], values) if self.cone([(0, t) for t in begin] + [(1, t)], 2, 2*WEIGHT) is not None]
        while keep and self.cone([(0, t) for t in begin] + [(1, t) for _, t in keep], 2, 2*TOTAL) is None:
            keep = keep[:len(keep)*2//3]
        return {i: reset["values"][i] for i, _ in keep}

    def affordable(self, facts, step=False):
        """Drop guesses that depend on too much logic, and stop at the total.
        Assertions of the source come first and may cost more."""
        out = []
        for f in facts:
            cap = 3*TOTAL if f.rank == ASSERTED else WEIGHT
            if self.cone([(None if f.step else 0 if step else 1, f.term)], 2, cap) is not None:
                out.append(f)
        asserted = sum(f.rank == ASSERTED for f in out)
        while out:
            total = 3*TOTAL if len(out) <= asserted else TOTAL if not asserted else 2*TOTAL
            if self.cone([(None if f.step else 0 if step else 1, f.term) for f in out], 2, total) is not None:
                break
            out = out[:max(asserted, len(out)*2//3) if len(out) > asserted else len(out)*2//3]
        return out


    @staticmethod
    def simple(facts):
        """All assertions and the shortest quarter of the guesses."""
        rest = [f for f in facts if f.rank != ASSERTED]
        return [f for f in facts if f.rank == ASSERTED] + sorted(rest, key=lambda f: len(f.text))[:len(rest)//4]

    def light(self, facts):
        """Facts with little logic behind them."""
        return [f for f in facts if self.cone([(None if f.step else 1, f.term)], 2, WEIGHT//3) is not None]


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


def initial_values(circuit):
    """Registers with a declared initial value for every bit."""
    out = {}
    for r in circuit.info["registers"]:
        init = r.get("init")
        if init is not None and "x" not in init and r["width"] <= 4096:
            out[r["id"]] = int(init, 2)
    return out


def beginnings(circuit, starts, following):
    """Ways to begin: reset inputs in the first sample, or the declared initial values."""
    out, best = [], None
    for start in starts:
        values, _ = settled(circuit, start, following)
        if values and (best is None or len(values) > best[0]):
            best = (len(values), start)
    if best:
        out.append((best[1], None))
    initial = initial_values(circuit)
    if initial:
        out.append(((), initial))
    return out or [((), None)]


class Result:
    """Facts that the solver confirmed, with the way the circuit begins."""
    def __init__(self, prover, start, initial, invariant, relations):
        self.prover, self.start, self.initial = prover, start, initial
        self.invariant, self.relations, self.groups, self.parts = invariant, relations, [], []
        self.queues = []    # Queues with their laws.
        self.shallow = []   # Smaller invariants with their depths, if this one needs more cycles.
        self.depth = 1      # Cycles in a row that the induction assumes.
        self.witness = 0    # Length of a random run that meets the start and all assumptions.

    @property
    def first(self):
        return 1 if self.start else 0

    @property
    def links(self):
        """All facts about one or two samples."""
        return self.relations + [f for _, rows in self.queues for f in rows]


def attempt(search, *args):
    """The result of a search, or None if the solver ran out of time."""
    try:
        return search(*args)
    except Limit:
        return None


def discover(circuit, starts, seconds=60, seed=1):
    """The best set of proved facts over the possible beginnings, or None."""
    if not circuit.bindings["next"]:
        return None
    prover = Prover(circuit)
    sim, rng = prover.sim, random.Random(seed)
    deadline, best = time.monotonic() + seconds, None
    options = beginnings(circuit, starts, prover.next)
    for n, (start, initial) in enumerate(options):
        first = 1 if start else 0
        runs = sim.runs(start, initial, seed=seed)
        if prover.assumed and sum(map(len, runs)) < 400:
            runs += prover.guided(start, initial, rng)
        if not runs:
            # No run meets the assumptions, so every claim would be empty.
            continue
        miner = Miner(circuit, sim, runs, first, start)
        began = time.monotonic()
        queues = [(q, screen(sim, laws(q), runs, first)) for q in Finder(miner).find()]
        queues = [(q, rows) for q, rows in queues if len(rows) == len(laws(q))]
        deadline += time.monotonic() - began    # Looking for queues does not shorten the rest.
        depth, shallow = 1, []
        invariant, stop = [], time.monotonic() + (deadline-time.monotonic())*(.6 if n+1 == len(options) else .4)
        if start or initial is not None:
            guesses = prover.affordable(screen(sim, miner.assertions() + [f for q, rows in queues for f in [*(x for x in rows if not x.step), *q["extra"]]] + miner.invariants(), runs, first))
            asserted, base, slow = [f for f in guesses if f.rank == ASSERTED], None, 0
            if len(asserted) > 3 and len(guesses) > len(asserted):
                # People often write assertions that carry each other. They need no guesses then.
                began = time.monotonic()
                limit = began + (deadline-began)*.4
                base = attempt(prover.entered, asserted, start, initial, limit, rng)
                base = base and attempt(prover.reachable, base, limit, rng)
                slow = time.monotonic() - began
                stop = max(stop, time.monotonic() + (deadline-time.monotonic())*.4)
            entered = attempt(prover.entered, guesses, start, initial, stop, rng)
            if entered is None:
                entered = attempt(prover.entered, prover.light(guesses), start, initial, stop + 5, rng)
            if entered is None:
                # Too much at once. The assertions with the simplest guesses may still go through.
                entered = attempt(prover.entered, prover.light(prover.simple(guesses)), start, initial,
                                  time.monotonic() + (deadline-time.monotonic())*.3, rng)
            pool = entered or []
            for smaller in (prover.simple, prover.light, None):
                if not pool or base and (stop - time.monotonic() < 2*slow or pool is not entered):
                    break       # With all guesses the same search takes longer.
                invariant = attempt(prover.reachable, pool, stop, rng)
                if invariant is not None or smaller is None:
                    break
                # Out of time. Assertions and the simplest guesses may still go through.
                pool = smaller(pool)
                stop = time.monotonic() + (deadline-time.monotonic())*.4
            invariant, depth = invariant or [], 1
            if base and sum(f.rank == ASSERTED for f in invariant) < len(base):
                invariant = base
            if entered and (pool is not entered or invariant is base):
                here = {id(f) for f in ([] if invariant is base else pool)} | {id(f) for f in invariant}
                invariant = prover.extend(invariant, [f for f in entered if id(f) not in here],
                                          time.monotonic() + (deadline-time.monotonic())*.5, rng)
            here = {id(f) for f in invariant}
            missing = [f for f in entered or [] if f.rank == ASSERTED and id(f) not in here]
            end = time.monotonic() + (deadline-time.monotonic())*.45
            for k, goal in enumerate(list(missing)):
                left = end - time.monotonic()
                if left < 2:
                    break
                if id(goal) in {id(f) for f in invariant}:
                    continue
                atoms, full = miner.conditions_for(prover, [goal])
                more = attempt(prover.strengthen, invariant, [goal], atoms, full, start, initial,
                               time.monotonic() + max(2, left/(len(missing)-k)), rng)
                if more and any(f is goal for f in more):
                    invariant = more
            here = {id(f) for f in invariant}
            missing = [f for f in missing if id(f) not in here]
            shallow = [(invariant, 1)]
            for deeper in (3, 8):
                if not missing or deadline-time.monotonic() < 4:
                    break
                try:
                    more = prover.deepen(invariant, missing, start, initial, deeper,
                                         time.monotonic() + (deadline-time.monotonic())*.4)
                except Limit:
                    break
                if more is not None and len(more) > len(invariant):
                    shallow.append((more, deeper))
                    invariant, depth, here = more, deeper, {id(f) for f in more}
                    missing = [f for f in missing if id(f) not in here]
        held = []
        for q, rows in queues:
            while q and not prover.queue(rows, invariant, time.monotonic() + (deadline-time.monotonic())*.3, rng):
                q = q.get("inner") or q["again"] and q["again"]()
                rows = laws(q) if q else []
            if q:
                held.append((q, rows))
        queues = held
        relations = prover.affordable(screen(sim, miner.visible() + miner.transitions(), runs, first), step=True)
        relations = prover.consequences(relations, invariant, deadline, rng) or []
        invariant = prover.distinct(invariant, [], deadline)
        relations = prover.distinct(relations, invariant, deadline)
        result = Result(prover, start, initial, invariant, relations)
        score = 2*len(invariant) + len(relations) + 20*len(queues) + 50*sum(f.rank == ASSERTED for f in invariant)
        result.witness, result.depth, result.queues = max(map(len, runs)), depth, queues
        result.shallow = shallow[:-1]
        if best is None or score > best[0]:
            best = (score, result)
        if time.monotonic() > deadline:
            break
    return best[1] if best and best[0] else None


WORK = 90000        # Longest proof about samples that the kernel should replay in one theorem.
PART = 240000       # The same for a part of the induction step.
ALL = 4000000       # For all parts of the step together.
GROUP = 48          # Facts about one or two samples in one theorem.


def certify(p, k, given, goals, seconds):
    """A proof that the given facts imply the goals, as (Lean text of what it uses, Lean text of
    its steps, clauses, work). Work counts the clauses, the hints, and twice the literals of derived clauses."""
    parts, rows = p.cone([(f[1] if f[0] == "at" else None, f[-1]) for f in given + goals], k), []
    clauses, _ = emit(k, p.jobs(parts) + [("given", f) for f in given] + [("goal", f) for f in goals], rows)
    model, steps = solve(clauses, seconds, proof=True)
    if model is not None:
        raise Unsupported("the facts do not follow from the premises")
    premises, less = range(len(given)), slim(p, k, parts, given, goals, steps, clauses, rows)
    if less:
        parts, premises, steps, clauses = less
    gaps = [n - m - 1 for m, n in zip([-1, *premises], premises)]
    return f"{uses(parts)}, {gaps}", lean_steps(steps, clauses), len(clauses), len(clauses)//4 + sum(len(h) + 2*len(c) for c, h in steps)


def essential(result, seconds):
    """The assertions with only those facts that their proof uses, directly or not."""
    p, depth, deadline = result.prover, result.depth, time.monotonic() + seconds
    facts, keep = result.invariant, {n for n, f in enumerate(result.invariant) if f.rank == ASSERTED}
    todo = set(keep)
    while todo and time.monotonic() < deadline:
        given = [("at", k, t) for k in range(depth+1) for t in p.assumed]
        skip = len(given)
        given += [("at", k, f.term) for k in range(depth) for f in facts]
        goals = [("at", depth, facts[n].term) for n in sorted(todo)]
        parts, rows = p.cone([(f[1], f[2]) for f in given + goals], depth+1), []
        jobs = p.jobs(parts)
        clauses, _ = emit(depth+1, jobs + [("given", f) for f in given] + [("goal", f) for f in goals], rows)
        model, steps = solve(clauses, deadline-time.monotonic(), proof=True)
        if model is not None:
            return None
        used = {h for _, hints in steps for h in hints}
        marks = [len(clauses)-x[1] for x in rows[len(jobs):len(jobs)+len(given)]]     # The clause that states each premise.
        todo = {(n-skip) % len(facts) for n, m in enumerate(marks) if n >= skip and m in used} - keep
        keep |= todo
    return None if todo else [facts[n] for n in sorted(keep)]


class TooLong(Unsupported):
    """A proof that the kernel should not replay. Names the facts that cause it, if known."""
    def __init__(self, facts=()):
        super().__init__("the proof of the invariant is too long")
        self.facts = facts


def finish_invariant(result, seconds):
    """Proofs of the start and of the step, the latter in parts of the invariant."""
    p, first, depth, deadline = result.prover, result.first, result.depth, time.monotonic() + seconds
    always = lambda k: [("at", f, t) for f in range(k) for t in p.assumed]
    begin = [("at", 0, t) for t in p.beginning(result.start, result.initial, result.invariant, depth)]
    def step(group):
        given = always(depth+1) + [("at", k, f.term) for k in range(depth) for f in facts]
        return certify(p, depth+1, given, [("at", depth, f.term) for f in group], max(1, deadline-time.monotonic()))
    facts, parts, hard, total = result.invariant, [], [], 0
    todo = [facts]
    while todo:
        group = todo.pop(0)
        proof = step(group)
        if proof[3] <= (PART if len(group) == 1 else PART//3):     # Short ones need less memory at a time.
            parts.append((group, proof))
            total += proof[3]
        elif len(group) > 1:
            todo[:0] = [group[:len(group)//2], group[len(group)//2:]]
        else:
            hard += group
        if total > ALL:
            heavy = sorted(parts, key=lambda x: -x[1][3]/len(x[0]))[:max(1, len(parts)//4)]
            hard += [f for g, _ in heavy for f in g]
            break
    if hard:
        raise TooLong(hard)
    # The invariant takes the order of its parts, and the proofs name their premises in that order.
    facts = [f for group, _ in parts for f in group]
    if len(parts) > 1:
        parts = [(group, step(group)) for group, _ in parts]
    at = [("at", k, f.term) for k in range(first, first+depth) for f in facts]
    base = certify(p, first+depth, begin + always(first+depth), at, seconds)
    if base[3] > 4*WORK:
        raise TooLong()
    result.invariant, result.parts = facts, [group for group, _ in parts]
    return dict(base=base, **{f"step_{n}": proof for n, (_, proof) in enumerate(parts)})


def finish(result, seconds=60):
    """Proofs of the start, the step and the groups of relations. Facts whose proof
    would be too long for the kernel are dropped from the result."""
    p, deadline, done, before = result.prover, time.monotonic() + seconds, {}, len(result.invariant)
    hard = set()
    def smaller():
        """Ever smaller invariants for the case that the proof is too long."""
        yield result.invariant, result.depth
        yield attempt(essential, result, seconds), result.depth
        for facts, depth in reversed(result.shallow):
            yield facts, depth
            yield attempt(essential, result, seconds), depth
        rest = result.invariant
        for _ in range(8):
            # Leave out the facts with the longest proofs, and all that depends on them.
            rest = [f for f in rest if id(f) not in hard]
            rest = attempt(p.reachable, rest, time.monotonic()+seconds/4, random.Random(1)) or p.light(rest)[:-1]
            yield rest, 1
    if result.invariant:
        for facts, depth in smaller():
            if not facts:
                continue
            result.invariant, result.depth = facts, depth
            try:
                done = finish_invariant(result, seconds)
                break
            except (Limit, Unsupported) as e:
                hard.update(id(f) for f in getattr(e, "facts", ()))
        else:
            raise Unsupported("no proof of the invariant is short enough")
    if len(result.invariant) != before:
        result.relations = p.consequences(result.relations, result.invariant, deadline, random.Random(1))
    both = [("at", k, t) for k in (0, 1) for t in [*p.assumed, *(f.term for f in result.invariant)]]
    def proofs(groups, room, whole=False):
        """The groups that have a proof, split where it is too long. All or nothing if `whole`."""
        out = []
        while groups:
            group = groups.pop(0)
            goals = [("over", f.term) if f.step else ("at", 0, f.term) for f in group]
            try:
                proof = certify(p, 2, both, goals, max(1, min(20, deadline-time.monotonic())))
            except (Limit, Unsupported):
                proof = None
            if proof is not None and proof[3] <= room:
                out.append((group, proof))
            elif len(group) > 1 and time.monotonic() < deadline:
                groups[:0] = [group[:len(group)//2], group[len(group)//2:]]
            elif whole:
                return None
        return out
    queues, result.queues = result.queues, []
    for q, rows in queues:
        proved = proofs([rows], WORK, True)
        if proved and sum(proof[3] for _, proof in proved) <= ALL:
            q["groups"] = [group for group, _ in proved]
            for k, (_, proof) in enumerate(proved):
                done[f"queue_{len(result.queues)}_{k}"] = proof
            result.queues.append((q, rows))
    found = proofs([result.relations[k:k+GROUP] for k in range(0, len(result.relations), GROUP)], WORK)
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
    parts, steps, _, work = certify(prover, 2, [("at", 0, t) for t in begin], [("at", 1, t) for t in values], seconds)
    if work > 4*WORK:
        raise Unsupported("the proof of the reset is too long")
    lo, top = min([*prover.gates, *prover.outputs]), min(prover.outputs)
    names = [f"{name}_shape", f"{name}_given", f"{name}_after"]
    return "\n".join([
        comment(said), f"def {name}_when : List (Expr 1) := {listed(map(term, begin))}",
        f"def {name}_values : List (Expr 1) := {listed(map(term, values))}",
        f"def {name}_proof : Proof := ⟨{parts},\n  {steps}⟩",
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
    moved = Result(prover, start, initial, *facts)
    moved.depth = result.depth
    return moved


def refuted(result, seed=7):
    """A random run on which some fact fails."""
    sim = result.prover.sim
    judge = Judge(sim, result.invariant + result.links)
    for r in sim.runs(result.start, result.initial, seed=seed):
        for k in range(result.first, len(r)):
            if judge.one(r[k]) or k+1 < len(r) and judge.two(r[k], r[k+1]):
                return True
    return False


def broken(result, seconds=20):
    """Whether the solver finds a gap in the same proof on this circuit."""
    p, first, depth = result.prover, result.first, result.depth
    always = lambda k: [(("a", f, n), f, t) for f in range(k) for n, t in enumerate(p.assumed)]
    begin = [(("b", n), 0, t) for n, t in enumerate(p.beginning(result.start, result.initial, result.invariant, result.depth))]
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
    keep = prover.distinct([Fact(claim, "", rank=0)], left, time.monotonic()+5) if left else [claim]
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
    """Lean text for the proved facts, the names of its theorems, and one row for each fact."""
    p, c = result.prover, result.prover.c
    lo = min([*p.gates, *p.outputs])
    top = min(p.outputs)
    label = {r["id"]: r["name"] for k in ("inputs", "events") for r in c.info[k]}
    if result.start:
        premise = " and ".join(f"{label.get(i, i)} = {v}" for i, v in result.start) + " at the first sample"
    elif result.initial:
        premise = "the registers hold their declared initial values at the first sample"
    else:
        premise = "none"
    if p.assumed:
        premise += (f", and the assumptions in the source hold at every sample"
                    f" (a random run of {result.witness} samples meets them)")
    begin = p.beginning(result.start, result.initial, result.invariant, result.depth) if result.invariant else []
    parts = " ++ ".join(f"{name}_part_{n}" for n in range(len(result.parts))) if result.invariant else "[]"
    out = [f"def {name}_part_{n} : List (Expr 1) := {listed([term(f.term) for f in group])}"
           for n, group in enumerate(result.parts if result.invariant else [])]
    out += [f"def {name} : Claim where", f"  always := {listed(map(term, p.assumed))}",
           f"  start := {listed(map(term, begin))}", f"  first := {result.first if result.invariant else 0}",
           f"  invariant := {parts}",
           f"theorem {name}_shape : shaped design {lo} {top} = true := by decide +kernel"]
    names, rows = [f"{name}_shape"], []
    for part, (parts, steps, _, _) in done.items():
        out.append(f"def {name}_{part}_proof : Proof := ⟨{parts},\n  {steps}⟩")
    context = f"(s : Env) (u : Nat → Env) (h : {name}.Assumed design s u) (t : Nat)"
    late = f" (late : {name}.first ≤ t)" if result.invariant else ""
    if result.invariant:
        out += [f"theorem {name}_base : {name}.base design {result.depth} {name}_base_proof = true := by decide +kernel",
                *(f"theorem {name}_step_{n} : {name}.step design {result.depth} {name}_step_{n}_proof {name}_part_{n} = true := by decide +kernel"
                  for n in range(len(result.parts)))]
        kept = f"Claim.kept {name}_shape {name}_step_0"
        for n in range(1, len(result.parts)):
            kept = f"({kept}).append (Claim.kept {name}_shape {name}_step_{n})"
        out.append(f"theorem {name}_step : {name}.Kept design {result.depth} {name}.invariant := {kept}")
        names += [f"{name}_base", *(f"{name}_step_{n}" for n in range(len(result.parts))), f"{name}_step"]
        for k, f in enumerate(result.invariant):
            out += [comment(f.text), f"theorem {name}_{k} {context}{late} :",
                    f"    ({term(f.term)} : Expr 1).eval (trace design s u t) = 1 :=",
                    f"  Claim.fact {k} rfl {name}_shape {name}_base {name}_step s u h t late"]
            names.append(f"{name}_{k}")
            rows.append(dict(claim=names[-1], fact=f.text, premise=premise, kind="invariant"))
    count = 0
    for n, group in enumerate(result.groups):
        facts = [f"(.over {term(f.term)})" if f.step else f"(.at 0 {term(f.term)})" for f in group]
        links = f"{name}_links_{n}"
        out += [f"def {links} : List Fact :=\n  {listed(facts)}",
                f"theorem {links}_given : {name}.gives design {links}_proof {links} = true := by decide +kernel"]
        names.append(f"{links}_given")
        for k, (f, text) in enumerate(zip(group, facts)):
            out += [comment(f.text), f"theorem {name}_fact_{count} {context}{late} :",
                    f"    ({text} : Fact).Holds 2 (from_ design s u t) :="]
            if result.invariant:
                out.append(f"  Claim.link {k} rfl {name}_shape {name}_base {name}_step {links}_given s u h t late")
            else:
                out.append(f"  Claim.free {k} rfl {name}_shape rfl {links}_given s u h t")
            names.append(f"{name}_fact_{count}")
            rows.append(dict(claim=names[-1], fact=f.text, premise=premise, kind="step" if f.step else "sample"))
            count += 1
    for n, (q, _) in enumerate(result.queues):
        text, mine = lean_queue(name, n, q, f"{context} (late : {name}.first ≤ t)", bool(result.invariant))
        out += text
        names += mine
        rows.append(dict(claim=mine[-2], fact=q["text"], premise=premise, kind="queue"))
    return "\n".join(out + [f"#print axioms {n}" for n in names]) + "\n", names, rows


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
