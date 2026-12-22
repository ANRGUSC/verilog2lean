"""Conditions implied by a wire value, used to remove unreachable don't-cares.

Yosys fills unselected branches with x, for example the data of a disabled
memory write. An x that a multiplexer cannot select under the condition that
consumes it needs no choice input. Every rule here overapproximates the set of
satisfying assignments, so a missed rule only leaves an extra choice."""

LIMIT = 96


def merge(p, q):
    if len(q) > len(p):
        p, q = q, p
    for k, v in q.items():
        if p.get(k, v) != v:
            return None
    return {**p, **q}


def absorb(cases):
    """Drop a case that is stricter than another. The union stays the same."""
    if len(cases) < 6 or len(cases) > 400:
        return cases
    items = sorted((frozenset(c.items()) for c in cases), key=len)
    kept = []
    for item in items:
        if not any(k <= item for k in kept):
            kept.append(item)
    return [dict(k) for k in kept]


class Facts:
    def __init__(self, cells):
        self.source = {}
        for c in cells.values():
            for i, b in enumerate(c["connections"].get("Y", [])):
                if type(b) is int:
                    self.source[b] = (c, i)
        self.memo = {}

    @staticmethod
    def operand(c, port, i):
        bits = c["connections"][port]
        if i < len(bits):
            return bits[i]
        signed = int(c["parameters"].get(port + "_SIGNED", "0"), 2)
        return bits[-1] if signed else "0"

    def every(self, pairs):
        out = [{}]
        for b, v in pairs:
            out = [m for p in out for q in self.cubes(b, v) if (m := merge(p, q)) is not None]
            out = absorb(out)
            if len(out) > LIMIT:
                return None
        return out

    def some(self, pairs):
        out = absorb([q for b, v in pairs for q in self.cubes(b, v)])
        return out if len(out) <= LIMIT else None

    def cubes(self, b, v):
        """Assignments, one of which holds whenever wire b has value v."""
        if b in ("0", "1"):
            return [{}] if int(b) == v else []
        if type(b) is not int:
            return [{}]
        if (b, v) not in self.memo:
            self.memo[b, v] = [{b: v}]  # Guards against combinational cycles.
            found = self.expand(b, v) if len(self.active) < 60 else None
            if found is not None:
                self.memo[b, v] = [m for q in found if (m := merge(q, {b: v})) is not None]
        return self.memo[b, v]

    active = ()

    def expand(self, b, v):
        if b not in self.source:
            return None
        c, i = self.source[b]
        kind, wires = c["type"], c["connections"]
        self.active = self.active + (b,)
        try:
            if kind == "$not":
                return self.cubes(self.operand(c, "A", i), 1 - v)
            if kind in ("$and", "$or"):
                pairs = [(self.operand(c, p, i), v) for p in "AB"]
                return self.every(pairs) if (kind == "$and") == bool(v) else self.some(pairs)
            if kind == "$mux":
                left = self.every([(wires["S"][0], 0), (wires["A"][i], v)])
                right = self.every([(wires["S"][0], 1), (wires["B"][i], v)])
                return None if left is None or right is None else left + right
            if kind not in ("$logic_and", "$logic_or", "$logic_not", "$reduce_or", "$reduce_bool",
                            "$reduce_and", "$eq", "$ne", "$eqx", "$nex"):
                return None
            if i:
                return [] if v else [{}]
            if kind in ("$eq", "$eqx", "$ne", "$nex"):
                n = max(len(wires["A"]), len(wires["B"]))
                pairs = [(self.operand(c, "A", k), self.operand(c, "B", k)) for k in range(n)]
                fixed = [(p, int(q)) if q in ("0", "1") else (q, int(p))
                         for p, q in pairs if q in ("0", "1") or p in ("0", "1")]
                if (kind in ("$eq", "$eqx")) == bool(v):
                    return self.every(fixed)
                # Unequal words differ somewhere. That needs a constant on one side.
                return self.some([(p, 1-q) for p, q in fixed]) if len(fixed) == n else None
            if kind == "$reduce_and":
                pairs = [(b, v) for b in wires["A"]]
                return self.every(pairs) if v else self.some(pairs)
            if kind in ("$logic_not", "$reduce_or", "$reduce_bool"):
                high = v if kind != "$logic_not" else 1 - v
                pairs = [(b, high) for b in wires["A"]]
                return self.some(pairs) if high else self.every(pairs)
            sides = []
            for p in "AB":
                pairs = [(b, v) for b in wires[p]]
                sides.append(self.some(pairs) if v else self.every(pairs))
            if None in sides:
                return None
            if (kind == "$logic_and") == bool(v):
                both = [m for p in sides[0] for q in sides[1] if (m := merge(p, q)) is not None]
                return both if len(both) <= LIMIT else None
            return sides[0] + sides[1]
        finally:
            self.active = self.active[:-1]

    def implied(self, b, v):
        cubes = self.cubes(b, v)
        if not cubes:
            return {}
        return {k: x for k, x in cubes[0].items() if all(q.get(k) == x for q in cubes[1:])}

    def exclusive(self, bits):
        """No two of these select wires can be high together."""
        if len(bits) > 300:
            return False
        sets = [self.cubes(b, 1) for b in bits]
        return all(merge(p, q) is None for i, ps in enumerate(sets)
                   for qs in sets[i+1:] for p in ps for q in qs)

    def skips_x(self, b):
        c = self.source.get(b, (None,))[0] if type(b) is int else None
        return c is not None and c["type"] == "$mux" and any(
            "x" in c["connections"][p] for p in "AB")

    def strip(self, bits, sel, value):
        """Follow x-filled multiplexers whose branch is fixed by sel = value."""
        if not any(self.skips_x(b) for b in bits):
            return bits
        known = self.implied(sel, value)
        out = []
        for b in bits:
            while self.skips_x(b):
                c, i = self.source[b]
                s = c["connections"]["S"][0]
                if s not in known:
                    break
                taken, other = ("B", "A") if known[s] else ("A", "B")
                if c["connections"][other][i] != "x":
                    break
                b = c["connections"][taken][i]
            out.append(b)
        return out

    def covers(self, selects):
        """The selects match every value of one small word, so none is never low."""
        sets = [self.cubes(b, 1) for b in selects]
        if any(not q for q in sets) or len(selects) > 256:
            return False
        shared = None
        for b in selects:
            c, i = self.source.get(b, (None, 0))
            leaves = [c] if c and c["type"] != "$reduce_or" else [
                self.source.get(x, (None, 0))[0] for x in c["connections"]["A"]] if c else [None]
            for leaf in leaves:
                if leaf is None or leaf["type"] not in ("$eq", "$logic_not", "$and", "$not"):
                    return False
                pins = {x for p in "AB" for x in leaf["connections"].get(p, []) if type(x) is int}
                shared = pins if shared is None else shared | pins
        if not shared or len(shared) > 8:
            return False
        order = sorted(shared)
        seen = set()
        for cube in (q for qs in sets for q in qs):
            if any(b not in cube for b in order):
                return False
            seen.add(tuple(cube[b] for b in order))
        return len(seen) == 1 << len(order)

    def never(self, b):
        return b == "0" or type(b) is int and not self.cubes(b, 1)


def binary(c, key, default="0"):
    text = c["parameters"].get(key, default)
    return int(text, 2) if set(text) <= {"0", "1"} else None


def memory_pins(c, facts):
    """Data and address pins of each write port, under that port's enable."""
    wires = dict(c["connections"])
    width, abits, ports = (binary(c, k) for k in ("WIDTH", "ABITS", "WR_PORTS"))
    enable, data, where = [], [], []
    for p in range(ports):
        es = ["0" if facts.never(e) else e for e in wires["WR_EN"][p*width:(p+1)*width]]
        ds = wires["WR_DATA"][p*width:(p+1)*width]
        at = wires["WR_ADDR"][p*abits:(p+1)*abits]
        live = set(es) - {"0"}
        if len(live) == 1:
            e, = live
            ds = facts.strip(ds, e, 1)
            at = facts.strip(at, e, 1)
        else:
            memo = {e: facts.strip(ds, e, 1) for e in live}
            ds = [memo[e][i] if e in memo else ds[i] for i, e in enumerate(es)]
        if not live:
            at = ["0"] * abits
        enable += es
        data += ["0" if e == "0" else d for d, e in zip(ds, es)]
        where += at
    wires.update(WR_EN=enable, WR_DATA=data, WR_ADDR=where)
    return wires


def settle_private(module, cells, facts):
    """Fix don't-cares in multiplexer trees that only one enabled pin reads.

    The tree is entered under the enable condition and each branch adds its
    select. A branch with no satisfying case is never observed, because no
    other logic reads the tree. Its x bits then stand for nothing."""
    users = {}
    for n, c in cells.items():
        for port, bits in c["connections"].items():
            if c["port_directions"][port] != "output":
                unit = len(c["connections"]["Y"]) if (c["type"], port) == ("$pmux", "B") else len(bits)
                for i, b in enumerate(bits):
                    if type(b) is int:
                        users.setdefault(b, set()).add((n, port, i//unit))
    for name, p in module["ports"].items():
        if p["direction"] != "input":
            for b in p["bits"]:
                users.setdefault(b, set()).add(("port", name))

    def meet(cases, more):
        if more is None:
            return cases
        out = [m for p in cases for q in more if (m := merge(p, q)) is not None]
        out = absorb(out)
        return out if len(out) <= LIMIT else cases

    def visit(user, bits, cases, depth):
        for n in {facts.source[b][0]["name"] for b in bits if b in facts.source}:
            c = cells[n]
            wires, kind = c["connections"], c["type"]
            if kind not in ("$mux", "$pmux") or depth > 40:
                continue
            if any(users.get(b, set()) - {user} for b in wires["Y"]):
                continue
            width = len(wires["Y"])
            low = cases
            for s in wires["S"]:
                low = meet(low, facts.cubes(s, 0))
            branches = [("A", 0, low)]  # Port, first bit, cases that select it.
            for i, s in enumerate(wires["S"]):
                branches.append(("B", i*width, meet(cases, facts.cubes(s, 1))))
            for port, at, inner in branches:
                part = wires[port][at:at+width]
                if not inner:
                    fixed = ["0" if b == "x" else b for b in part]
                    wires[port] = wires[port][:at] + fixed + wires[port][at+width:]
                else:
                    visit((n, port, at//width), part, inner, depth + 1)

    for name, c in cells.items():
        wires = c["connections"]
        if "D" in wires and len(wires.get("EN", [])) == 1:
            enable = facts.cubes(wires["EN"][0], binary(c, "EN_POLARITY"))
            visit((name, "D", 0), wires["D"], enable, 0)


BITWISE = {"$not", "$pos", "$and", "$or", "$xor", "$xnor", "$mux", "$pmux", "$bwmux"}


def looped(cells):
    """Combinational cells on a cycle through whole words, by Tarjan's method."""
    source = {b: n for n, c in cells.items() if [k for k, v in c["port_directions"].items() if v == "output"] == ["Y"]
              for b in c["connections"]["Y"]}
    index, low, on, stack, found = {}, {}, set(), [], set()
    def inputs(n):
        c = cells[n]
        return {source[b] for k, bits in c["connections"].items() if k != "Y" for b in bits if b in source}
    graph = {n: inputs(n) for n in set(source.values())}
    for root in graph:
        if root in index:
            continue
        work = [(root, iter(graph[root]))]
        index[root] = low[root] = len(index)
        stack.append(root)
        on.add(root)
        while work:
            n, rest = work[-1]
            for m in rest:
                if m not in index:
                    index[m] = low[m] = len(index)
                    stack.append(m)
                    on.add(m)
                    work.append((m, iter(graph[m])))
                    break
                if m in on:
                    low[n] = min(low[n], index[m])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[n])
                if low[n] == index[n]:
                    part = []
                    while not part or part[-1] != n:
                        part.append(stack.pop())
                        on.discard(part[-1])
                    if len(part) > 1 or n in graph[n]:
                        found.update(part)
    return found


def split_loops(cells):
    """Cut bitwise words on a cycle into bits. Real cycles remain and are refused."""
    out = dict(cells)
    for n in looped(cells):
        c = cells[n]
        wires, kind = c["connections"], c["type"]
        width = len(wires["Y"])
        if kind not in BITWISE or width == 1:
            continue
        del out[n]
        for i in range(width):
            pins = dict(Y=[wires["Y"][i]])
            for k in wires:
                if k == "Y":
                    continue
                if k == "S" and kind in ("$mux", "$pmux"):
                    pins[k] = wires[k]
                elif k == "B" and kind == "$pmux":
                    pins[k] = wires[k][i::width]
                else:
                    pins[k] = [Facts.operand(c, k, i)]
            signs = {k: "0" for k in ("A_SIGNED", "B_SIGNED") if k in c["parameters"]}
            name = f"{n}[{i}]"
            out[name] = dict(c, name=name, connections=pins, parameters={**c["parameters"], **signs})
    return out


def simplify(module):
    """Drop don't-cares that no execution can observe, then drop unused logic."""
    named = {n: dict(c, name=n) for n, c in module["cells"].items()}
    module = dict(module, cells=split_loops(named))
    facts = Facts(module["cells"])
    cells = {}
    for name, c in module["cells"].items():
        wires, kind = dict(c["connections"]), c["type"]
        if kind == "$mux":
            for port, value in (("A", 0), ("B", 1)):
                wires[port] = facts.strip(wires[port], wires["S"][0], value)
        elif kind == "$pmux":
            n = len(wires["Y"])
            wires["B"] = [b for i, s in enumerate(wires["S"])
                          for b in facts.strip(wires["B"][i*n:(i+1)*n], s, 1)]
            if "x" in wires["A"] and facts.covers(wires["S"]):
                wires["A"] = ["0" if b == "x" else b for b in wires["A"]]
        elif kind == "$mem_v2" and binary(c, "WR_PORTS"):
            wires = memory_pins(c, facts)
        elif "D" in wires and len(wires.get("EN", [])) == 1:
            wires["D"] = facts.strip(wires["D"], wires["EN"][0], binary(c, "EN_POLARITY"))
        cells[name] = dict(c, connections=wires)
    settle_private(module, cells, facts)
    combinational = {n for n, c in cells.items()
                     if [k for k, v in c["port_directions"].items() if v == "output"] == ["Y"]
                     and c["type"].startswith("$") and c["type"] != "$anyconst"}
    source = {b: n for n in combinational for b in cells[n]["connections"]["Y"]}
    pending = [b for p in module["ports"].values() if p["direction"] != "input" for b in p["bits"]]
    live = set(cells) - combinational
    for n in live:
        pending += [b for k, bits in cells[n]["connections"].items()
                    if cells[n]["port_directions"][k] != "output" for b in bits]
    seen = set()
    while pending:
        n = source.get(pending.pop())
        if n is None or n in seen:
            continue
        seen.add(n)
        pending += [b for k, bits in cells[n]["connections"].items() if k != "Y" for b in bits]
    return dict(module, cells={n: c for n, c in cells.items() if n in live or n in seen})
