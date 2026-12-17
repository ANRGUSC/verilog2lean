"""Turn flattened Yosys JSON into a typed synchronous circuit."""
from collections import Counter
import graphlib
from .expr import Unsupported, inp, lit, concat, arithmetic, unary

DFF = {"$dff", "$dffe", "$sdff", "$sdffe", "$sdffce"}


def param(c, key, default=None):
    val = c["parameters"].get(key, default)
    if val is None or not set(val) <= {"0", "1"}:
        raise Unsupported(f"non-binary or missing {key} in {c['type']}")
    return int(val, 2)


class Circuit:
    def __init__(self, module, nondet=False, *, events=False, ports_only=False):
        self.events = events
        self.ports_only = ports_only
        self.edge_for = {}
        self.domains = {}
        self.nondet = nondet
        self.module = module
        self.drivers = {}
        self.info = {k: [] for k in ("inputs", "registers", "choices", "gates", "outputs")}
        self.info["cell_counts"] = dict(Counter(c["type"] for c in module["cells"].values()))
        self.info["clock"] = None
        self.info["events"] = []
        self.info["ports_only"] = ports_only
        self.info["excluded_prints"] = []
        self.info["event_mode"] = events
        self.info["initial_state"] = "arbitrary"
        self.info["init_attributes"] = {name: wire["attributes"]["init"]
            for name, wire in module["netnames"].items() if "init" in wire["attributes"]}
        self.bindings = {k: [] for k in ("gates", "next", "outputs")}
        self.serial = 0
        self.label = "top"

    def allocate(self, bank, name, width, **extra):
        self.serial += 1
        row = dict(id=self.serial, name=name, width=width, **extra)
        self.info[bank].append(row)
        return self.serial

    def drive(self, bits, idx):
        for offset, b in enumerate(bits):
            if type(b) is not int or b in self.drivers:
                raise Unsupported(f"constant destination or duplicate driver on bit {b}")
            self.drivers[b] = (idx, len(bits), offset)

    def choice(self, width, reason):
        if not self.nondet:
            raise Unsupported(f"{reason} at {self.label}. Use --nondet for explicit fresh inputs")
        return inp(width, self.allocate("choices", self.label, width, reason=reason))

    def read(self, bits):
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
            elif b in self.drivers:
                idx, width, off = self.drivers[b]
                while j < len(bits) and self.drivers.get(bits[j]) == (idx, width, off+j-i):
                    j += 1
                parts.append(inp(width, idx).bits(off, j-i))
            else:
                raise Unsupported(f"unresolved or high-impedance bit {b} at {self.label}")
            i = j
        return concat(parts)

    def gate(self, c):
        op = c["type"].removeprefix("$")
        signals = c["connections"]
        w = len(signals["Y"])
        a = self.read(signals["A"])
        sa = bool(param(c, "A_SIGNED", "0"))
        if op == "slice":
            return a.bits(param(c, "OFFSET"), w)
        if "B" not in signals:
            return unary(op, a, w, sa)
        b = self.read(signals["B"])
        sb = bool(param(c, "B_SIGNED", "0"))
        if op == "mux":
            return self.read(signals["S"]).mux(b, a)
        if op == "pmux":
            s = self.read(signals["S"])
            if b.w != w*s.w or a.w != w:
                raise Unsupported("invalid parallel mux widths")
            result = a
            for i in range(s.w):
                result = s.bits(i, 1).mux(b.bits(i*w, w), result)
            if s.w == 1:
                return result
            conflict = s.bin("and", s.bin("sub", lit(s.w, 1))).nz()
            return conflict.mux(self.choice(w, "parallel mux multiple selects"), result)
        if op == "concat":
            return concat([a, b])
        if op == "shiftx":
            # Dynamic part select. Each out-of-range bit is unspecified.
            mask = lit(a.w, (1 << a.w)-1)
            valid = arithmetic("shift", mask, b, w, False, sb)
            data = arithmetic("shift", a, b, w, False, sb)
            return data.bin("or", valid.inv().bin("and", self.choice(w, "part select padding")))
        return arithmetic(op, a, b, w, sa, sb)

    def reg(self, c, idx):
        signals = c["connections"]
        op = c["type"]
        d = self.read(signals["D"])
        old = inp(len(signals["Q"]), idx)
        def active(key):
            bit = self.read(signals[key])
            return bit if param(c, key+"_POLARITY") else bit.inv()
        if op in ("$dffe", "$sdffe", "$adffe"):
            d = active("EN").mux(d, old)
        if "SRST" in signals:
            reset = self.read(list(reversed(c["parameters"]["SRST_VALUE"])))
            d = active("SRST").mux(reset, d)
        if op == "$sdffce":
            d = active("EN").mux(d, old)
        if self.events:
            d = inp(1, self.edge_for[idx]).mux(d, old)
            if op in ("$adff", "$adffe"):
                reset = self.read(list(reversed(c["parameters"]["ARST_VALUE"])))
                d = active("ARST").mux(reset, d)
        if old.w != d.w:
            raise Unsupported("inconsistent register width")
        return d

    def build(self):
        m = self.module
        ports = m["ports"]
        clock_bits = {}
        for name, port in ports.items():
            bits = port["bits"]
            if port["direction"] == "input":
                self.drive(bits, self.allocate("inputs", name, len(bits)))
                if len(bits) == 1:
                    clock_bits[bits[0]] = name
            elif port["direction"] != "output":
                raise Unsupported(f"inout port {name}")
        reg_ids, producers, gates = {}, {}, {}
        wire_names = {tuple(w["bits"]): name for name, w in m["netnames"].items() if not w["hide_name"]}
        for name, c in sorted(m["cells"].items()):
            wires = c["connections"]
            kind = c["type"]
            if kind == "$scopeinfo" and not wires:
                continue
            if kind == "$print" and self.ports_only and "output" not in c["port_directions"].values():
                self.info["excluded_prints"].append(dict(name=name, src=c["attributes"].get("src")))
                continue
            if kind in DFF or (self.events and kind in ("$adff", "$adffe")):
                clk = wires["CLK"]
                if len(clk) != 1 or clk[0] not in clock_bits:
                    raise Unsupported("derived or non-scalar clock")
                clock = dict(name=clock_bits[clk[0]], edge="rising" if param(c,"CLK_POLARITY") else "falling")
                if not self.events:
                    if self.info["clock"] not in (None, clock):
                        raise Unsupported("multiple clocks or mixed edges")
                    self.info["clock"] = clock
                else:
                    key = (clock["name"], clock["edge"])
                    if key not in self.domains:
                        self.domains[key] = self.allocate("events", ".".join(key), 1, clock=clock)
                q = wires["Q"]
                idx = self.allocate("registers", wire_names.get(tuple(q), name), len(q), cell=name, kind=kind)
                self.drive(q, idx)
                reg_ids[name] = idx
                if self.events:
                    self.edge_for[idx] = self.domains[key]
                    self.info["registers"][-1]["event"] = self.domains[key]
            elif kind.startswith("$") and {k for k,v in c["port_directions"].items() if v=="output"} == {"Y"} and "A" in wires:
                gates[name] = c
                for b in wires["Y"]:
                    if b in producers:
                        raise Unsupported("overlapping combinational drivers")
                    producers[b] = name
            else:
                raise Unsupported(f"unsupported cell {kind} at {name}")
        deps = {}
        for name, c in gates.items():
            deps[name] = sorted({producers[b] for k,v in c["connections"].items() if k!="Y"
                                 for b in v if b in producers})
        try:
            order = list(graphlib.TopologicalSorter(deps).static_order())
        except graphlib.CycleError as err:
            raise Unsupported(f"combinational cycle {err}") from err
        for name in order:
            self.label = name
            c = gates[name]
            rhs = self.gate(c)
            bits = c["connections"]["Y"]
            if rhs.w != len(bits):
                raise Unsupported("output width mismatch at "+name)
            idx = self.allocate("gates", name, rhs.w, kind=c["type"], src=c["attributes"].get("src"))
            self.drive(bits, idx)
            self.bindings["gates"].append((idx,rhs))
        for name, idx in reg_ids.items():
            self.label = name
            self.bindings["next"].append((idx, self.reg(m["cells"][name], idx)))
        for name, p in ports.items():
            if p["direction"] == "output":
                self.label = name
                rhs = self.read(p["bits"])
                idx = self.allocate("outputs", name, rhs.w)
                self.bindings["outputs"].append((idx, rhs))
        if not self.info["outputs"]:
            raise Unsupported("no observable outputs")
        return self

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
