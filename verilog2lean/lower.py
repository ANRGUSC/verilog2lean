"""Turn flattened Yosys JSON into a typed synchronous circuit."""
from collections import Counter
import graphlib
from .expr import Unsupported, inp, lit, concat, arithmetic, unary
from .facts import Facts, simplify

DFF = {"$dff", "$dffe", "$sdff", "$sdffe", "$sdffce"}
ASYNC = {"$adff", "$adffe", "$aldff", "$aldffe", "$dffsr", "$dffsre"}
LATCH = {"$dlatch", "$adlatch", "$dlatchsr", "$sr"}
CHECKS = {"$check", "$assert", "$assume", "$cover", "$live", "$fair"}
FEATURES = {"levels", "latches", "tristate", "assertions", "opaque"}
FREE = {"$anyseq", "$anyconst"}
MEMORY_BITS = 1 << 22


def param(c, key, default=None):
    val = c["parameters"].get(key, default)
    if val is None or not set(val) <= {"0", "1"}:
        raise Unsupported(f"non-binary or missing {key} in {c['type']}")
    return int(val, 2)


def largest(bits):
    """Upper bound of an unsigned word with some constant bits."""
    return sum(1 << i for i, b in enumerate(bits) if b != "0")


def begun(module):
    """An assertion or assumption in an initial block counts only in the first sample.

    Yosys marks it with a trigger that has no signal."""
    once = [n for n, c in module["cells"].items() if c["type"] == "$check" and param(c, "TRG_ENABLE", "0")
            and not param(c, "TRG_WIDTH", "0")]
    if not once:
        return module
    cells = dict(module["cells"])
    fresh = 1 + max((b for wires in [c["connections"].values() for c in cells.values()] +
                     [[w["bits"] for w in module["netnames"].values()]] + [[p["bits"] for p in module.get("ports", {}).values()]]
                     for bits in wires for b in bits if type(b) is int), default=1)
    gate = lambda kind, **wires: dict(hide_name=1, type=kind, parameters={}, attributes={}, connections=wires,
                                      port_directions={k: "output" if k == "Y" else "input" for k in wires})
    cells["$first_sample"] = gate("$initstate", Y=[fresh])
    for n in once:
        fresh += 1
        enable = dict(gate("$and", A=cells[n]["connections"]["EN"], B=[cells["$first_sample"]["connections"]["Y"][0]], Y=[fresh]),
                      parameters=dict(A_SIGNED="0", B_SIGNED="0", A_WIDTH="1", B_WIDTH="1", Y_WIDTH="1"))
        cells[f"{n}$enable"] = enable
        cells[n] = dict(cells[n], parameters=dict(cells[n]["parameters"], TRG_ENABLE="0"), connections=dict(cells[n]["connections"], EN=[fresh]))
    return dict(module, cells=cells)


class Circuit:
    def __init__(self, module, nondet=False, *, events=False, ports_only=False, features=(), witness=None):
        # Only for tests. A witness picks one selected branch instead of a fresh
        # choice, so its behavior is one of those that the ordinary model allows.
        self.witness = witness
        self.features = frozenset(features)
        if self.features - FEATURES:
            raise Unsupported("unknown lowering feature")
        self.levels = "levels" in self.features
        if self.levels and events:
            raise Unsupported("choose event inputs or sampled clock levels")
        self.events = events
        self.ports_only = ports_only
        self.edge_for = {}
        self.domains = {}
        self.previous = {}
        self.nondet = nondet
        self.module = module = simplify(begun(dict(module, ports=module.get("ports", {}))))
        self.facts = Facts(module["cells"])
        self.drivers = {}
        self.external = {}
        self.driven = set()
        self.clock_bits = {}
        self.info = {k: [] for k in ("inputs", "registers", "choices", "gates", "outputs")}
        self.info["cell_counts"] = dict(Counter(c["type"] for c in module["cells"].values()))
        self.info["clock"] = None
        self.info["events"] = []
        self.info["ports_only"] = ports_only
        self.info["excluded_prints"] = []
        self.info["event_mode"] = events
        self.info["features"] = sorted(self.features)
        self.info["checks"] = []
        self.info["opaque"] = []
        self.info["initial_state"] = "arbitrary"
        self.info["init_attributes"] = {name: wire["attributes"]["init"]
            for name, wire in module["netnames"].items() if "init" in wire["attributes"]}
        self.initial = {}
        for wire in module["netnames"].values():
            for b, v in zip(wire["bits"], reversed(wire["attributes"].get("init", ""))):
                if v in "01":
                    self.initial[b] = v
        self.bindings = {k: [] for k in ("gates", "next", "outputs")}
        self.serial = 0
        self.label = "top"

    def allocate(self, bank, name, width, **extra):
        self.serial += 1
        row = dict(id=self.serial, name=name, width=width, **extra)
        self.info[bank].append(row)
        return self.serial

    def drive(self, bits, idx, bank=None):
        table = self.drivers if bank is None else bank
        for offset, b in enumerate(bits):
            if type(b) is not int or b in table:
                raise Unsupported(f"constant destination or duplicate driver on bit {b}")
            table[b] = (idx, len(bits), offset)

    def choice(self, width, reason):
        if not self.nondet:
            raise Unsupported(f"{reason} at {self.label}. Use --nondet for explicit fresh inputs",
                              need="nondet")
        return inp(width, self.allocate("choices", self.label, width, reason=reason))

    def read(self, bits, bank=None):
        table = self.drivers if bank is None else bank
        parts = []
        i = 0
        while i < len(bits):
            b, j = bits[i], i+1
            if b in ("0", "1"):
                while j < len(bits) and bits[j] in ("0", "1"):
                    j += 1
                parts.append(lit(j-i, int("".join(reversed(bits[i:j])), 2)))
            elif b == "x":
                while j < len(bits) and bits[j] == "x":
                    j += 1
                parts.append(self.choice(j-i, "unknown"))
            elif b in table:
                idx, width, off = table[b]
                while j < len(bits) and table.get(bits[j]) == (idx, width, off+j-i):
                    j += 1
                parts.append(inp(width, idx).bits(off, j-i))
            elif type(b) is int and b not in self.driven:
                while j < len(bits) and type(bits[j]) is int and bits[j] not in self.driven:
                    j += 1
                parts.append(self.choice(j-i, "undriven net"))
            else:
                raise Unsupported(f"unresolved or high-impedance bit {b} at {self.label}")
            i = j
        return concat(parts)

    def gate(self, c):
        op = c["type"].removeprefix("$")
        signals = c["connections"]
        if op == "tribuf":
            return self.tristate(c)
        if op in ("anyseq", "opaque"):
            return self.choice(len(signals["Y"]), "free formal input" if op == "anyseq" else "opaque cell output")
        w = len(signals["Y"])
        sa = bool(param(c, "A_SIGNED", "0"))
        if op == "mux":
            a, b = self.read(signals["A"]), self.read(signals["B"])
            return self.read(signals["S"]).mux(b, a)
        a = self.read(signals["A"])
        if op == "slice":
            return a.bits(param(c, "OFFSET"), w)
        if op == "bmux":
            index = self.read(signals["S"])
            return arithmetic("shr", a, self.scaled(index, w), w, False, False)
        if op == "demux":
            index = self.read(signals["S"])
            return arithmetic("shl", a, self.scaled(index, a.w), w, False, False)
        if "B" not in signals:
            return unary(op, a, w, sa)
        sb = bool(param(c, "B_SIGNED", "0"))
        b = self.read(signals["B"])
        if op == "bwmux":
            s = self.read(signals["S"])
            return a.bin("and", s.inv()).bin("or", b.bin("and", s))
        if op == "bweqx":
            return a.bin("xor", b).inv()
        if op == "pmux":
            s = self.read(signals["S"])
            if b.w != w*s.w or a.w != w:
                raise Unsupported("invalid parallel mux widths")
            result = a
            for i in range(s.w) if self.witness != "first" else reversed(range(s.w)):
                result = s.bits(i, 1).mux(b.bits(i*w, w), result)
            if self.witness or s.w == 1 or self.facts.exclusive(signals["S"]):
                return result
            conflict = s.bin("and", s.bin("sub", lit(s.w, 1))).nz()
            return conflict.mux(self.choice(w, "parallel mux multiple selects"), result)
        if op == "concat":
            return concat([a, b])
        if op == "shiftx":
            # Dynamic part select. Each out-of-range bit is unspecified.
            data = arithmetic("shift", a, b, w, False, sb)
            nonnegative = not sb or signals["B"][-1] == "0"
            if nonnegative and largest(signals["B"]) + w <= a.w:
                return data
            mask = lit(a.w, (1 << a.w)-1)
            valid = arithmetic("shift", mask, b, w, False, sb)
            return data.bin("or", valid.inv().bin("and", self.choice(w, "part select padding")))
        value = arithmetic(op, a, b, w, sa, sb)
        if op in ("div", "mod") and "1" not in signals["B"]:
            # HDL division by zero yields x, whatever the total IR operator gives.
            return b.nz().mux(value, self.choice(w, "division by zero"))
        return value

    @staticmethod
    def scaled(index, unit):
        """A word offset as a bit offset, in enough bits to hold the product."""
        w = index.w + unit.bit_length()
        return index.resize(w).bin("mul", lit(w, unit))

    def tristate(self, c):
        """Drive the enabled value. An idle port shows the outside drive."""
        signals = c["connections"]
        out = signals["Y"]
        idle = []
        for b in out:
            idle.append(self.read([b], self.external) if b in self.external
                        else self.choice(1, "high-impedance output"))
        return self.read(signals["EN"]).mux(self.read(signals["A"]), concat(idle))

    def active(self, c, key):
        bit = self.read(c["connections"][key])
        return bit if param(c, key+"_POLARITY") else bit.inv()

    def fires(self, bits, rising):
        """Clock condition for one update. None means every sample is an edge."""
        if len(bits) != 1:
            raise Unsupported("derived or non-scalar clock", need="levels")
        if self.levels:
            now, old = self.read(bits), inp(1, self.previous[bits[0]])
            return now.bin("and", old.inv()) if rising else old.bin("and", now.inv())
        if bits[0] not in self.clock_bits:
            raise Unsupported("derived or non-scalar clock", need="levels")
        clock = dict(name=self.clock_bits[bits[0]], edge="rising" if rising else "falling")
        if not self.events:
            if self.info["clock"] not in (None, clock):
                raise Unsupported("multiple clocks or mixed edges", need="events")
            self.info["clock"] = clock
            return None
        key = (clock["name"], clock["edge"])
        if key not in self.domains:
            self.domains[key] = self.allocate("events", ".".join(key), 1, clock=clock)
        return inp(1, self.domains[key])

    def bitwise(self, c, set_key, clear_key, value):
        """Per-bit set and clear. Clear has priority, as in the cell library."""
        def word(key):
            bits = self.read(c["connections"][key])
            return bits if param(c, key+"_POLARITY") else bits.inv()
        return value.bin("or", word(set_key)).bin("and", word(clear_key).inv())

    def reg(self, c, idx):
        signals = c["connections"]
        op = c["type"]
        d = self.read(c["connections"]["D"])
        old = inp(len(signals["Q"]), idx)
        if op in ("$dffe", "$sdffe", "$adffe", "$aldffe", "$dffsre"):
            d = self.active(c, "EN").mux(d, old)
        if "SRST" in signals:
            reset = self.read(list(reversed(c["parameters"]["SRST_VALUE"])))
            d = self.active(c, "SRST").mux(reset, d)
        if op == "$sdffce":
            d = self.active(c, "EN").mux(d, old)
        if self.events:
            d = inp(1, self.edge_for[idx]).mux(d, old)
        elif self.levels:
            d = self.fires(signals["CLK"], bool(param(c, "CLK_POLARITY"))).mux(d, old)
        if op in ("$adff", "$adffe"):
            reset = self.read(list(reversed(c["parameters"]["ARST_VALUE"])))
            d = self.active(c, "ARST").mux(reset, d)
        if op in ("$aldff", "$aldffe"):
            d = self.active(c, "ALOAD").mux(self.read(signals["AD"]), d)
        if op in ("$dffsr", "$dffsre"):
            d = self.bitwise(c, "SET", "CLR", d)
        if old.w != d.w:
            raise Unsupported("inconsistent register width")
        return d

    def latch(self, c, idx):
        """The transparent value. The stored copy follows it at every sample."""
        op, signals = c["type"], c["connections"]
        value = inp(len(signals["Q"]), idx)
        if op != "$sr":
            value = self.active(c, "EN").mux(self.read(c["connections"]["D"]), value)
        if op == "$adlatch":
            reset = self.read(list(reversed(c["parameters"]["ARST_VALUE"])))
            value = self.active(c, "ARST").mux(reset, value)
        if op in ("$dlatchsr", "$sr"):
            value = self.bitwise(c, "SET", "CLR", value)
        return value

    def memory_shape(self, c):
        """A memory is one register. Word a occupies bits a*width upward."""
        if c["type"] != "$mem_v2":
            raise Unsupported(f"unsupported cell {c['type']}")
        size, width = param(c, "SIZE"), param(c, "WIDTH")
        if param(c, "RD_WIDE_CONTINUATION", "0") or param(c, "WR_WIDE_CONTINUATION", "0"):
            raise Unsupported("wide memory ports")
        if param(c, "RD_PORTS") and param(c, "RD_CLK_ENABLE"):
            raise Unsupported("clocked memory read port")
        if size*width > MEMORY_BITS:
            raise Unsupported(f"memory exceeds {MEMORY_BITS} bits")
        return size, width

    def address(self, c, bits):
        """Bit offset of an address, and its range check if one is needed."""
        size, width = self.memory_shape(c)
        base = param(c, "OFFSET", "0")
        word = self.read(bits)
        checks = []
        if base:
            checks.append(lit(word.w, base).cmp("ule", word))
            word = word.bin("sub", lit(word.w, base))
        if largest(bits) - base >= size:
            checks.append(word.cmp("ult", lit(word.w, size)))
        ok = None
        for x in checks:
            ok = x if ok is None else ok.bin("and", x)
        return self.scaled(word, width), ok

    def memory_read(self, c, port):
        size, width = self.memory_shape(c)
        signals = c["connections"]
        abits = param(c, "ABITS")
        offset, ok = self.address(c, signals["RD_ADDR"][port*abits:(port+1)*abits])
        def pick(word):
            return arithmetic("shr", word, offset, width, False, False)
        contents = c["parameters"]["INIT"]
        if param(c, "WR_PORTS"):
            value = pick(inp(size*width, self.memories[self.label]))
        else:
            contents = contents.rjust(size*width, contents[0] if len(contents) == 1 else "x")
            value = pick(lit(size*width, int(contents.replace("x", "0"), 2)))
            unknown = int("".join("1" if b == "x" else "0" for b in contents), 2)
            if unknown and self.reaches_unknown(contents, width, size, signals["RD_ADDR"][port*abits:(port+1)*abits],
                                                param(c, "OFFSET", "0")):
                mask = pick(lit(size*width, unknown))
                value = value.bin("or", mask.bin("and", self.choice(width, "uninitialized memory word")))
        return value if ok is None else ok.mux(value, self.choice(width, "address outside memory"))

    @staticmethod
    def reaches_unknown(contents, width, size, bits, base):
        top = min(size, largest(bits) - base + 1)
        return "x" in contents[len(contents) - top*width:]

    def memory_write(self, c, idx):
        size, width = self.memory_shape(c)
        signals = c["connections"]
        abits, total = param(c, "ABITS"), size*width
        value = inp(total, idx)
        clocked = c["parameters"]["WR_CLK_ENABLE"][::-1]
        rising = c["parameters"]["WR_CLK_POLARITY"][::-1]
        ports = param(c, "WR_PORTS")
        priority = c["parameters"].get("WR_PRIORITY_MASK", "0")[::-1]
        applied = []
        # Within one process a later write wins, so ports apply in ascending order.
        for p in range(ports):
            enables = signals["WR_EN"][p*width:(p+1)*width]
            bits = signals["WR_DATA"][p*width:(p+1)*width]
            where = signals["WR_ADDR"][p*abits:(p+1)*abits]
            if set(enables) == {"0"}:
                continue
            enable, data = self.read(enables), self.read(bits)
            offset, ok = self.address(c, where)
            wide = max(total, offset.w)
            def place(word):
                return word.resize(wide).bin("shl", offset.resize(wide)).resize(total)
            mask, word = place(enable), place(data.bin("and", enable))
            after = value.bin("and", mask.inv()).bin("or", word)
            if ok is not None:
                after = ok.mux(after, value)
            if clocked[p] == "1":
                edge = self.fires(signals["WR_CLK"][p:p+1], rising[p] == "1")
                if edge is not None:
                    after = edge.mux(after, value)
            elif not self.levels:
                raise Unsupported("level-sensitive memory write", need="levels")
            for q, rivals, at, happens in applied:
                if priority[p*ports+q:p*ports+q+1] == "1":
                    continue
                # Two processes, one address. The source fixes no order.
                overlap = [a if b != "0" and a != "0" else "0" for a, b in zip(enables, rivals)]
                if set(overlap) == {"0"} or self.never_meet(enables, rivals, where, at):
                    continue
                both = self.read(rivals).bin("and", enable)
                same = self.read(where).cmp("eq", self.read(at))
                for x in (happens, edge if clocked[p] == "1" else None, ok):
                    same = same if x is None else same.bin("and", x)
                doubt = same.mux(place(both), lit(total, 0))
                some = place(self.choice(width, "simultaneous writes from two processes"))
                after = after.bin("and", doubt.inv()).bin("or", some.bin("and", doubt))
            applied.append((p, enables, where, edge if clocked[p] == "1" else None))
            gate = self.allocate("gates", f"{self.label}.write{p}", total, kind="$memwr",
                                 src=c["attributes"].get("src"))
            self.bindings["gates"].append((gate, after))
            value = inp(total, gate)
        return value

    def never_meet(self, enables, rivals, where, at):
        """Distinct addresses or exclusive enables, from the select logic."""
        if any(a != b and a in ("0", "1") and b in ("0", "1") for a, b in zip(where, at)):
            return True
        pairs = {(a, b) for a, b in zip(enables, rivals) if a != "0" and b != "0"}
        return all("1" not in p and self.facts.exclusive(list(p)) for p in pairs if p[0] != p[1]) and \
            all(a != b for a, b in pairs)

    def triggers(self, c):
        """Pairs of a signal and an edge that a clocked assertion waits for."""
        bits = c["connections"].get("TRG", [])
        if not bits or not param(c, "TRG_ENABLE", "0"):
            return []
        return [(b, up == "1") for b, up in zip(bits, reversed(c["parameters"]["TRG_POLARITY"]))]

    def triggered(self, c):
        """The condition that a clocked assertion looks now, or None if it always does,
        and whether the condition covers all its triggers."""
        pairs = self.triggers(c)
        if not pairs:
            return None, True
        if not (self.events or self.levels):
            clock, same = self.info["clock"], [(self.clock_bits.get(b), "rising" if up else "falling") for b, up in pairs]
            # Every sample is an edge of the only clock. Edges of other signals are not modeled.
            seen = clock is None or (clock["name"], clock["edge"]) in same
            return (None, True) if seen else (lit(1, 0), False)
        known = []
        for b, up in pairs:
            if self.levels:
                known.append(self.fires([b], up))
            elif (self.clock_bits.get(b), "rising" if up else "falling") in self.domains:
                known.append(self.fires([b], up))
        gate = known[0] if known else lit(1, 0)
        for x in known[1:]:
            gate = gate.bin("or", x)
        return gate, len(known) == len(pairs)

    def checked(self, name, c):
        """Expose an assertion as an output, never as an assumption."""
        flavor = c["parameters"].get("FLAVOR", c["type"].removeprefix("$"))
        if flavor not in ("assert", "assume", "cover"):
            raise Unsupported(f"unsupported {flavor} obligation")
        enable, value = self.read(c["connections"]["EN"]), self.read(c["connections"]["A"])
        rhs = enable.bin("and", value) if flavor == "cover" else enable.inv().bin("or", value)
        gate, whole = self.triggered(c)
        if gate is not None and (whole or flavor != "assert"):
            # Between the edges of its clock the source demands nothing. If some trigger is
            # not modeled, an assumption counts for less, and an assertion for more.
            rhs = gate.bin("and", rhs) if flavor == "cover" else gate.inv().bin("or", rhs)
        label = f"{flavor}:{name}"
        trigger = [self.clock_bits.get(b, str(b)) for b in c["connections"].get("TRG", [])]
        self.info["checks"].append(dict(output=label, flavor=flavor, trigger=trigger, src=c["attributes"].get("src"),
                                        **({} if whole else {"trigger_not_modeled": True})))
        self.bindings["outputs"].append((self.allocate("outputs", label, 1), rhs))

    def classify(self):
        """Sort cells into storage, combinational producers and obligations."""
        m = self.module
        producers, comb, storage, latches, memories, checks = {}, {}, {}, {}, {}, {}
        self.constants = storage_free = {}
        def produce(name, bits):
            for b in bits:
                if b in producers:
                    raise Unsupported("overlapping combinational drivers")
                producers[b] = name
        for name, c in sorted(m["cells"].items()):
            kind, wires = c["type"], c["connections"]
            outputs = {k for k, v in c["port_directions"].items() if v == "output"}
            if kind == "$scopeinfo" and not wires:
                continue
            if kind == "$print" and not outputs:
                if not self.ports_only:
                    raise Unsupported(f"unsupported cell $print at {name}", need="ports_only")
                self.info["excluded_prints"].append(dict(name=name, src=c["attributes"].get("src")))
            elif kind in CHECKS and not outputs:
                if "assertions" not in self.features:
                    raise Unsupported(f"unsupported cell {kind} at {name}", need="assertions")
                checks[name] = c
            elif kind in DFF or kind in ASYNC:
                if kind in ASYNC and not (self.events or self.levels):
                    raise Unsupported(f"unsupported cell {kind} at {name}", need="events")
                storage[name] = c
            elif kind in LATCH:
                if "latches" not in self.features:
                    raise Unsupported(f"unsupported cell {kind} at {name}", need="latches")
                latches[name] = c
                produce(name, wires["Q"])
            elif kind == "$mem_v2":
                self.memory_shape(c)
                memories[name] = c
                width = param(c, "WIDTH")
                for p in range(param(c, "RD_PORTS")):
                    produce((name, p), wires["RD_DATA"][p*width:(p+1)*width])
            elif kind == "$tribuf":
                if "tristate" not in self.features:
                    raise Unsupported(f"unsupported cell {kind} at {name}", need="tristate")
                comb[name] = c
                produce(name, wires["Y"])
            elif kind in ("$anyconst", "$initstate", "$ff"):
                # Registers without a clock: constant, one only in the first sample, or new in each sample.
                storage_free[name] = c
            elif kind == "$anyseq":
                comb[name] = c
                produce(name, wires["Y"])
            elif kind in ("$specify2", "$specify3", "$specrule"):
                raise Unsupported(f"path delay or timing check at {name}", need="zero_delay")
            elif not kind.startswith("$") or kind.startswith("$paramod"):
                # A cell without a body. Its outputs may do anything at any time.
                if "inout" in c["port_directions"].values():
                    raise Unsupported(f"opaque cell {kind} with a bidirectional pin at {name}")
                if "opaque" not in self.features:
                    raise Unsupported(f"unsupported cell {kind} at {name}", need="opaque")
                pins = [b for k in sorted(outputs) for b in wires[k]]
                self.info["opaque"].append(dict(name=name, type=kind, src=c["attributes"].get("src")))
                if pins:
                    comb[name] = dict(c, type="$opaque", connections=dict(Y=pins), port_directions=dict(Y="output"))
                    produce(name, pins)
            elif kind.startswith("$") and outputs == {"Y"} and "A" in wires:
                comb[name] = c
                produce(name, wires["Y"])
            else:
                raise Unsupported(f"unsupported cell {kind} at {name}")
        return producers, comb, storage, latches, memories, checks

    def build(self):
        m = self.module
        ports = m["ports"]
        producers, comb, storage, latches, memories, checks = self.classify()
        self.driven = set(producers) | {b for c in self.constants.values() for b in c["connections"].get("Y") or c["connections"]["Q"]} | {b for c in storage.values() for b in c["connections"]["Q"]}
        inouts = {}
        for name, port in ports.items():
            bits = port["bits"]
            if port["direction"] == "inout":
                if "tristate" not in self.features:
                    raise Unsupported(f"inout port {name}", need="tristate")
                inouts[name] = bits
                idx = self.allocate("inputs", name, len(bits), direction="inout")
                self.drive(bits, idx, self.external)
                for offset, b in enumerate(bits):
                    if b not in self.driven:
                        self.driven.add(b)
                        self.drivers[b] = (idx, len(bits), offset)
            elif port["direction"] == "input":
                self.drive(bits, self.allocate("inputs", name, len(bits)))
                self.driven.update(bits)
                if len(bits) == 1:
                    self.clock_bits[bits[0]] = name
            elif port["direction"] != "output":
                raise Unsupported(f"inout port {name}")
        wire_names = {tuple(w["bits"]): name for name, w in m["netnames"].items() if not w["hide_name"]}
        def initial(bits):
            known = "".join(self.initial.get(b, "x") for b in reversed(bits))
            return {} if set(known) <= {"x"} else dict(init=known)
        reg_ids, latch_ids, free, self.memories = {}, {}, {}, {}
        for name, c in storage.items():
            q, clk = c["connections"]["Q"], c["connections"]["CLK"]
            rising = bool(param(c, "CLK_POLARITY"))
            if self.levels:
                self.remember(clk)
            else:
                self.label = name
                self.fires(clk, rising)
            idx = self.allocate("registers", wire_names.get(tuple(q), name), len(q), cell=name,
                                kind=c["type"], **initial(q))
            self.drive(q, idx)
            reg_ids[name] = idx
            if self.events:
                key = (self.clock_bits[clk[0]], "rising" if rising else "falling")
                self.edge_for[idx] = self.domains[key]
                self.info["registers"][-1]["event"] = self.domains[key]
        for name, c in checks.items():
            pairs = self.triggers(c)
            self.label = name
            if self.levels:
                for b, _ in pairs:
                    self.remember([b])
            elif self.events and len(pairs) == 1 and pairs[0][0] in self.clock_bits:
                self.fires([pairs[0][0]], pairs[0][1])
        for name, c in self.constants.items():
            y = c["connections"].get("Y") or c["connections"]["Q"]
            known = dict(init="1") if c["type"] == "$initstate" else initial(y)
            idx = self.allocate("registers", wire_names.get(tuple(y), name), len(y), cell=name, kind=c["type"], **known)
            self.drive(y, idx)
            free[name] = idx
        for name, c in latches.items():
            q = c["connections"]["Q"]
            latch_ids[name] = self.allocate("registers", wire_names.get(tuple(q), name), len(q),
                                            cell=name, kind=c["type"], **initial(q))
        for name, c in memories.items():
            size, width = self.memory_shape(c)
            writes = param(c, "WR_PORTS")
            if not writes:
                continue
            if self.levels:
                for p in range(writes):
                    if c["parameters"]["WR_CLK_ENABLE"][::-1][p] == "1":
                        self.remember(c["connections"]["WR_CLK"][p:p+1])
            init = c["parameters"]["INIT"]
            known = {} if set(init) <= {"x"} else dict(init=init)
            label = c["parameters"].get("MEMID", name).lstrip("\\")
            self.memories[name] = self.allocate("registers", label, size*width, cell=name,
                                                kind="$mem_v2", words=size, word_width=width, **known)
        self.check_clock_use(comb, storage, latches, memories, checks)
        items = dict(comb)
        items.update({k: latches[k] for k in latches})
        reads = {}
        for name, c in memories.items():
            abits = param(c, "ABITS")
            for p in range(param(c, "RD_PORTS")):
                reads[name, p] = c["connections"]["RD_ADDR"][p*abits:(p+1)*abits]
        deps = {}
        for name, c in items.items():
            pins = [b for k, v in c["connections"].items() if c["port_directions"][k] == "input" for b in v]
            deps[name] = sorted({producers[b] for b in pins if b in producers}, key=str)
        for key, pins in reads.items():
            deps[key] = sorted({producers[b] for b in pins if b in producers}, key=str)
        try:
            order = list(graphlib.TopologicalSorter(deps).static_order())
        except graphlib.CycleError as err:
            raise Unsupported(f"combinational cycle {err}") from err
        for name in order:
            if name in reads:
                cell, p = name
                self.label = cell
                c = memories[cell]
                width = param(c, "WIDTH")
                bits, rhs, kind = c["connections"]["RD_DATA"][p*width:(p+1)*width], self.memory_read(c, p), "$memrd"
                name = f"{cell}.read{p}"
            else:
                self.label = name
                c = items[name]
                kind = c["type"]
                if name in latches:
                    bits, rhs = c["connections"]["Q"], self.latch(c, latch_ids[name])
                else:
                    bits, rhs = c["connections"]["Y"], self.gate(c)
            if rhs.w != len(bits):
                raise Unsupported("output width mismatch at "+name)
            idx = self.allocate("gates", name, rhs.w, kind=kind, src=c["attributes"].get("src"))
            self.drive(bits, idx)
            self.bindings["gates"].append((idx, rhs))
        for name, idx in reg_ids.items():
            self.label = name
            self.bindings["next"].append((idx, self.reg(storage[name], idx)))
        for name, idx in free.items():
            c = self.constants[name]
            w = param(c, "WIDTH", "1")
            self.bindings["next"].append((idx, self.read(c["connections"]["D"]) if c["type"] == "$ff" else
                                          lit(1, 0) if c["type"] == "$initstate" else inp(w, idx)))
        for name, idx in latch_ids.items():
            self.bindings["next"].append((idx, self.read(latches[name]["connections"]["Q"])))
        for name, idx in self.memories.items():
            self.label = name
            self.bindings["next"].append((idx, self.memory_write(memories[name], idx)))
        for bit, idx in self.previous.items():
            self.bindings["next"].append((idx, self.read([bit])))
        for name, p in ports.items():
            if p["direction"] in ("output", "inout"):
                self.label = name
                rhs = self.read(p["bits"])
                idx = self.allocate("outputs", name, rhs.w)
                self.bindings["outputs"].append((idx, rhs))
                self.enable_output(name, p, comb, producers)
        for name, c in checks.items():
            self.label = name
            self.checked(name, c)
        if not self.info["outputs"]:
            raise Unsupported("no observable outputs")
        return self

    def remember(self, clk):
        if len(clk) != 1:
            raise Unsupported("non-scalar clock")
        if clk[0] not in self.previous:
            name = self.clock_bits.get(clk[0], f"net{clk[0]}")
            self.previous[clk[0]] = self.allocate("registers", "$previous."+name, 1, cell=None,
                                                  kind="$previous")

    def enable_output(self, name, port, comb, producers):
        """Report which bits the design drives, beside the resolved value."""
        cells = [comb.get(producers.get(b)) for b in port["bits"]]
        buffered = [c is not None and c["type"] == "$tribuf" for c in cells]
        if port["direction"] != "inout" and not any(buffered):
            return
        terms = []
        for b, c, z in zip(port["bits"], cells, buffered):
            if z:
                terms.append(self.read(c["connections"]["EN"]))
            else:
                ours = b in ("0", "1") or b in producers or self.drivers.get(b) != self.external.get(b)
                terms.append(lit(1, int(ours)))
        self.bindings["outputs"].append((self.allocate("outputs", name+"$oe", len(terms)), concat(terms)))

    def check_clock_use(self, comb, storage, latches, memories, checks):
        """Find clocks that also act as data. Only sampled levels model both."""
        used = set()
        clocks = set()
        for c in [*storage.values(), *memories.values(), *latches.values(), *comb.values(), *checks.values()]:
            for k, bits in c["connections"].items():
                if c["port_directions"][k] != "input":
                    continue
                (clocks if k in ("CLK", "WR_CLK", "RD_CLK", "TRG") else used).update(bits)
        for p in self.module["ports"].values():
            if p["direction"] != "input":
                used.update(p["bits"])
        both = sorted(self.clock_bits[b] for b in clocks & used if b in self.clock_bits)
        self.info["clock_as_data"] = both
        if both and latches and not self.levels:
            raise Unsupported("latch and clock level interact", need="levels")
        if clocks and latches and not (self.levels or self.events):
            # Inputs may change between two clock edges while the latch is open. A model
            # with one sample for each edge would miss the value that it catches then.
            raise Unsupported("latch beside clocked registers needs samples between clock edges", need="events")

    def emit(self):
        code = ["import Verilog2Lean.Validate", "open Verilog2Lean.Circuit", "namespace Generated",
                "set_option maxRecDepth 8192", "set_option maxHeartbeats 4000000"]
        for bank, rows in self.bindings.items():
            names = []
            for start in range(0, len(rows), 32):
                name = bank+str(start)
                names.append(name)
                terms = [f"⟨{e.w}, {idx}, {e}⟩" for idx, e in rows[start:start+32]]
                code.append(f"def {name} : List Binding := [\n  "+",\n  ".join(terms)+"]")
            code.append(f"def bank_{bank} : List Binding := ["+", ".join(names)+"].flatten")
        code.append("def design : Netlist := ⟨bank_gates, bank_next, bank_outputs⟩")
        rows = self.info["inputs"] + self.info["choices"] + self.info["events"]
        ports = ", ".join(f"({r['width']}, {r['id']})" for r in rows)
        code.append(f"#guard design.valid [{ports}]")
        code.extend(["theorem compiled_trace (s : Env) (u : Nat → Env) (t : Nat) :",
            "    design.compiledObserve (design.compiledStateAt s u t) (u t) =",
            "    design.observe (design.stateAt s u t) (u t) := design.trace_correct s u t",
            "#print axioms compiled_trace", "end Generated"])
        return "\n".join(code)+"\n"
