"""Run a circuit on random stimulus to see which facts might hold.

The circuit terms become one Python function that computes a whole sample.
Samples only suggest facts and refute wrong ones early. Nothing here is trusted."""
import functools
import random


class Coder:
    """Python source for circuit terms. Deep terms are split over local names."""
    def __init__(self):
        self.lines, self.count = [], 0

    def local(self, code):
        self.count += 1
        self.lines.append(f"t{self.count} = {code}")
        return f"t{self.count}"

    def code(self, t):
        text, depth = self.term(t)
        return text

    def term(self, t):
        text, depth = self.build(t)
        if depth > 12:
            return self.local(text), 0
        return text, depth

    def build(self, t):
        tag, w = t[0], t[1]
        mask = (1 << w) - 1
        if tag == "input":
            return f"w{t[2]}", 0
        if tag == "lit":
            return hex(t[2]), 0
        if tag == "inv":
            a, d = self.term(t[2])
            return f"({a} ^ {mask:#x})", d+1
        if tag == "slice":
            a, d = self.term(t[3])
            if t[3][1] == t[2] + w:
                return f"({a} >> {t[2]})", d+1
            return f"({a} >> {t[2]} & {mask:#x})", d+1
        if tag == "zext":
            return self.term(t[2])
        if tag == "sext":
            a, d = self.term(t[2])
            top = 1 << t[2][1] >> 1
            return f"(({a} ^ {top:#x}) - {top:#x} & {mask:#x})", d+1
        if tag == "mux":
            s, d = self.term(t[2])
            a, e = self.term(t[3])
            b, f = self.term(t[4])
            return f"({a} if {s} else {b})", max(d, e, f)+1
        if tag == "cat":
            a, d = self.term(t[2])
            b, e = self.term(t[3])
            return f"({a} << {t[3][1]} | {b})", max(d, e)+1
        op = t[2]
        a, d = self.term(t[3])
        b, e = self.term(t[4])
        deep = max(d, e)+1
        if tag == "cmp":
            if op[0] == "s":
                top = 1 << t[3][1] >> 1
                a, b = f"({a} ^ {top:#x})", f"({b} ^ {top:#x})"
            return f"({a} {'==' if op == 'eq' else '<' if op[1:] == 'lt' else '<='} {b})", deep
        if op in ("and", "or", "xor"):
            return f"({a} {'&' if op == 'and' else '|' if op == 'or' else '^'} {b})", deep
        if op in ("add", "sub", "mul"):
            return f"({a} {'+' if op == 'add' else '-' if op == 'sub' else '*'} {b} & {mask:#x})", deep
        return f"_{op}({a}, {b}, {w})", deep


def _signed(a, w):
    return a - (1 << w) if a >> (w-1) else a


def _shl(a, b, w):
    return a << b & (1 << w)-1 if b < w else 0


def _lshr(a, b, w):
    return a >> b if b < w else 0


def _ashr(a, b, w):
    return _signed(a, w) >> min(b, w) & (1 << w)-1


def _udiv(a, b, w):
    return a // b if b else 0


def _urem(a, b, w):
    return a % b if b else a


def _sdiv(a, b, w):
    a, b = _signed(a, w), _signed(b, w)
    q = abs(a) // abs(b) if b else 0
    return (-q if (a < 0) != (b < 0) else q) & (1 << w)-1


def _srem(a, b, w):
    a, b = _signed(a, w), _signed(b, w)
    r = abs(a) % abs(b) if b else abs(a)
    return (-r if a < 0 else r) & (1 << w)-1


HELPERS = {f.__name__: f for f in (_shl, _lshr, _ashr, _udiv, _urem, _sdiv, _srem)}


def literals(t, out):
    """Constants of a term by width."""
    if t[0] == "lit":
        out.setdefault(t[1], set()).add(t[2])
    for x in t:
        if type(x) is tuple:
            literals(x, out)


def patterns(circuit):
    """Fields that the circuit compares with constants, as {wire: {(low, width, value)}}.
    An instruction decoder, for example, needs exact values that random inputs rarely have."""
    out = {}
    aliases = {}
    def bits(t):
        """Source of each bit as (wire, position), or None."""
        tag, w = t[0], t[1]
        if tag == "input":
            return aliases.get(t[2]) or [(t[2], k) for k in range(w)]
        if tag == "slice":
            return bits(t[3])[t[2]:t[2]+w]
        if tag == "cat":
            return bits(t[3]) + bits(t[2])
        if tag == "zext":
            a = bits(t[2])
            return a + [None]*(w-len(a))
        return [None]*w
    def visit(t):
        if t[0] == "cmp" and t[2] == "eq":
            for a, b in ((t[3], t[4]), (t[4], t[3])):
                if b[0] == "lit" and a[1] > 1:
                    source = bits(a)
                    k = 0
                    while k < len(source):
                        n = k+1
                        while source[k] and n < len(source) and source[n] == (source[k][0], source[k][1]+n-k):
                            n += 1
                        if source[k]:
                            out.setdefault(source[k][0], set()).add((source[k][1], n-k, b[2] >> k & (1 << n-k)-1))
                        k = n
        for x in t:
            if type(x) is tuple:
                visit(x)
    for bank in ("gates", "next", "outputs"):
        for i, e in circuit.bindings[bank]:
            visit(e.tree)
            if bank == "gates" and e.tree[0] in ("input", "slice", "cat"):
                source = bits(e.tree)
                if None not in source:
                    aliases[i] = source
    return out


def named_wires(circuit, limit=60):
    """Gates that carry a whole named wire of the source, as {number: name}."""
    gates = {i: e.w for i, e in circuit.bindings["gates"]}
    out, taken = {}, {r["name"] for k in ("inputs", "registers", "outputs") for r in circuit.info[k]}
    for name, w in circuit.module["netnames"].items():
        if w["hide_name"] or name[0] == "$" or name in taken or len(w["bits"]) > 64:
            continue
        first = circuit.drivers.get(w["bits"][0])
        if first and first[0] in gates and first[1] == len(w["bits"]) and first[2] == 0 and \
                all(circuit.drivers.get(b) == (first[0], first[1], k) for k, b in enumerate(w["bits"])):
            if first[0] not in out or len(name) < len(out[first[0]]):
                out[first[0]] = name
    return dict(sorted(out.items(), key=lambda x: (x[1].count("."), x[0]))[:limit])


def leaves(t):
    """The wires that a term reads."""
    if t[0] == "input":
        return [t]
    return [x for u in t if type(u) is tuple for x in leaves(u)]


class Simulator:
    def __init__(self, circuit):
        self.c, info = circuit, circuit.info
        self.named = named_wires(circuit)
        widths = {i: e.w for i, e in circuit.bindings["gates"]}
        self.registers = [(i, e.w) for i, e in circuit.bindings["next"]]
        self.inputs = [(r["id"], r["width"]) for k in ("inputs", "choices", "events") for r in info[k]]
        self.outputs = [(i, e.w) for i, e in circuit.bindings["outputs"]]
        self.assumed = {r["id"] for r in info["outputs"] if r["name"] in
                        {x["output"] for x in info["checks"] if x["flavor"] == "assume"}}
        self.wires = [*self.registers, *self.inputs, *self.outputs, *((i, widths[i]) for i in self.named)]
        # Assertions also become facts about the wires that they read.
        here = {i for i, _ in self.wires}
        asked = {x["output"] for x in info["checks"] if x["flavor"] == "assert"}
        ids = {r["id"] for r in info["outputs"] if r["name"] in asked}
        self.wires += [(i, widths[i]) for i in sorted({x[2] for i, e in circuit.bindings["outputs"] if i in ids for x in leaves(e.tree)} - here)
                       if i in widths]
        self.place = {i: k for k, (i, _) in enumerate(self.wires)}
        coder = Coder()
        tup = lambda names: "(" + "".join(n + ", " for n in names) + ")"
        for bank in ("gates", "outputs"):
            for i, e in circuit.bindings[bank]:
                coder.lines.append(f"w{i} = {coder.code(e.tree)}")
        nxt = [coder.code(e.tree) for _, e in circuit.bindings["next"]]
        head = [f"def cycle(s, u):"]
        if self.registers:
            head.append(" " + tup(f"w{i}" for i, _ in self.registers) + " = s")
        if self.inputs:
            head.append(" " + tup(f"w{i}" for i, _ in self.inputs) + " = u")
        source = head + [" " + x for x in coder.lines]
        source.append(f" return {tup(f'w{i}+0' for i, _ in self.wires)}, {tup(n + '+0' for n in nxt)}")
        space = dict(HELPERS)
        exec(compile("\n".join(source), "<circuit>", "exec"), space)
        self.cycle = space["cycle"]
        self.patterns = {i: sorted(p) for i, p in patterns(circuit).items()}
        self.constants = {}
        for bank in circuit.bindings.values():
            for _, e in bank:
                literals(e.tree, self.constants)

    def word(self, rng, w, now, wire=None):
        """Values near the constants and registers of the design reach more behaviour."""
        if w == 1:
            return rng.getrandbits(1)
        fields = self.patterns.get(wire)
        if fields and rng.random() < .7:
            v = self.word(rng, w, now)
            for low, n, x in rng.sample(fields, min(len(fields), rng.randint(1, 5))):
                v = v & ~((1 << n)-1 << low) | x << low
            return v
        r = rng.random()
        if r < .45 or w > 256:
            return rng.getrandbits(w)
        if r < .6:
            return rng.choice((0, 1, (1 << w)-1, 1 << rng.randrange(w)))
        if r < .8 and self.constants.get(w):
            return rng.choice(self.pool[w])
        same = self.same.get(w)
        if same and now is not None:
            return now[rng.choice(same)]
        return rng.getrandbits(min(w, 4))

    def runs(self, start=(), initial=None, count=24, length=48, seed=1, budget=200000, hold=1):
        """Sample sequences. The first `hold` samples have the start inputs, or the state has the
        initial values. Assumptions of the design hold in all samples."""
        rng = random.Random(seed)
        self.pool = {w: sorted(v) for w, v in self.constants.items()}
        self.same = {}
        for k, (_, w) in enumerate(self.registers):
            self.same.setdefault(w, []).append(k)
        start, resets, out = dict(start), dict(start), []
        cost = len(self.wires) + sum(len(b) for b in self.c.bindings.values())
        length = max(12, min(length, budget*10 // (cost*max(1, count))))
        inputs = range(len(self.inputs))
        small = [self.place[i] for i, w in self.registers if w <= 6]
        seen = {}       # Runs and samples in which a small register has a value, and how often.
        for n in range(2*count):
            run, u, prefix = [], None, 0
            if n >= count and out:
                # Go on from a state in which some small register has a rare value.
                rare = sorted(seen.values(), key=lambda x: x[0])[:12]
                if not rare:
                    break
                _, r, t = rng.choice(rare)
                run, state, u = list(out[r][0][:t]), out[r][1][t], out[r][2][t]
                prefix = len(run)
            else:
                state = tuple(rng.getrandbits(w) for _, w in self.registers)
                if initial is not None:
                    state = tuple(initial.get(i, x) for (i, _), x in zip(self.registers, state))
            states, words = ([], []) if not prefix else (list(out[r][1][:t]), list(out[r][2][:t]))
            odds = {i: rng.choice((.05, .3, .5, .7, .95)) for i, w in self.inputs if w == 1}
            slow, again = rng.choice((0, .3, .8, .95)), rng.choice((0, 0, .03))
            stay = {i: rng.choice((slow, slow, .3, .95)) if slow > .5 else slow for i, _ in self.inputs}
            def fresh(k):
                i, w = self.inputs[k]
                if i in resets:
                    on = len(run) < hold or rng.random() < again
                    return resets[i] if on else 1-resets[i] if i not in self.events else rng.getrandbits(1)
                if u is not None and rng.random() < stay[i]:
                    return u[k]
                return int(rng.random() < odds[i]) if w == 1 else self.word(rng, w, state, i)
            for _ in range(length):
                for trial in range(60):
                    if trial % 20 == 0:
                        new = [fresh(k) for k in inputs]
                    else:       # Change one input that a violated assumption reads.
                        k = rng.choice(self.support[rng.choice(broken)] or inputs)
                        i, w = self.inputs[k]
                        if i in resets:
                            new[k] = fresh(k)
                        elif u is not None and rng.random() < .5:
                            new[k] = u[k]
                        else:
                            new[k] = 1-new[k] if w == 1 else self.word(rng, w, state, i)
                    view, after = self.cycle(state, tuple(new))
                    broken = [i for i in self.assumed if not view[self.place[i]]]
                    if not broken:
                        break
                else:
                    break
                run.append(view)
                states.append(state)
                words.append(u)
                state, u = after, new
            if len(run) > max(1, prefix):
                for t in range(prefix, len(run)):
                    for k in small:
                        at = seen.setdefault((k, run[t][k]), [0, len(out), t])
                        at[0] += 1
                out.append((run, states, words))
        return [r for r, _, _ in out]

    @functools.cached_property
    def support(self):
        """Positions of the inputs that each assumption reads, without the way through registers."""
        trees = {i: e.tree for bank in ("gates", "outputs") for i, e in self.c.bindings[bank]}
        position, out = {i: k for k, (i, _) in enumerate(self.inputs)}, {}
        for a in self.assumed:
            todo, seen = [a], set()
            while todo:
                i = todo.pop()
                if i not in seen:
                    seen.add(i)
                    if i in trees:
                        todo += [x[2] for x in leaves(trees[i])]
            out[a] = sorted(position[i] for i in seen if i in position)
        return out

    @property
    def events(self):
        return {r["id"] for r in self.c.info["events"]}

    def follow(self, state, rng, steps):
        """A few samples from a given state, or fewer if an assumption fails."""
        out = []
        for _ in range(steps):
            view, after = self.cycle(state, tuple(self.word(rng, w, state, i) for i, w in self.inputs))
            if not all(view[self.place[i]] for i in self.assumed):
                break
            out.append(view)
            state = after
        return out
