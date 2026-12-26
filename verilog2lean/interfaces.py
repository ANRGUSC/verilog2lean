"""Check a design against the rules of its interfaces, without written assertions.

  python3 -m verilog2lean.interfaces FILES --top TOP --out build/Top.lean

The tool recognizes interfaces by the names of the ports, and writes a checker:
a module around the design, with a few registers and one assertion for each rule
that the design must obey. For rules that the surroundings must obey it writes
assumptions. The checker is ordinary SystemVerilog. Read it to see what was
checked. Then the usual search proves each assertion, or finds a run on which it
fails, or leaves it open.

Recognized: AXI4, AXI4-Lite and AXI-Stream channels, other valid/ready
handshakes, Wishbone, APB and FIFO ports. AXI, Wishbone and APB rules come from
their specifications. For other handshakes, holding a request until it is accepted is
only a common convention, and the report says so."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from .automatic import automatic
from .expr import Unsupported
from .frontend import Options, ident
from .induct import Prover, beginnings
from .invariants import Explorer

COUNT = 8       # Width of the counters for open transactions.
PAYLOAD = re.compile(r"(data|addr|last|first|user|keep|strb|strobe|id|dest|tag|op|opcode|func|mask|be|we|wr|write|rw|len|size|burst|prot"
                     r"|cache|lock|qos|region|resp|bits|payload|sop|eop|empty|mod|instr|pc|byteen|wdata|rdata|command|cmd|type|index)"
                     r"\d*(_?[io])?", re.I)
AXI = dict(aw="addr id len size burst lock cache prot qos region user atop", w="data strb last user", b="resp id user",
           ar="addr id len size burst lock cache prot qos region user", r="data resp last id user")


class Rule:
    """One statement about a port of the design. `must` holds in every cycle without reset."""
    def __init__(self, name, must, says, standard, design):
        self.name, self.must, self.says, self.standard, self.design = name, must, says, standard, design
        self.check = f"assert:{name}"       # The assertion in the translated checker.


class Checker:
    def __init__(self, circuit, top, params=None, files=()):
        info = circuit.info
        self.c, self.top, self.params, self.files = circuit, top, params or {}, files
        named = [r for r in info["inputs"] + info["outputs"] if re.fullmatch(r"[A-Za-z_]\w*", r["name"])]
        if any(r.get("direction") == "inout" for r in info["inputs"]):
            raise Unsupported("bidirectional port")
        if len([r for r in info["inputs"]]) != sum(r in named for r in info["inputs"]):
            raise Unsupported("a port name that needs an escape")
        self.inputs = {r["name"]: r["width"] for r in named if r in info["inputs"]}
        self.outputs = {r["name"]: r["width"] for r in named if r in info["outputs"]}
        self.width = {**self.inputs, **self.outputs}
        self.clock, edge = self.find_clock()
        self.edge = {"rising": "posedge", "falling": "negedge"}[edge]
        self.reset = self.find_reset()
        self.at = f"{self.edge} {self.clock}"
        # Registers of the checker follow an asynchronous reset between clock edges, like those of the design.
        single = re.fullmatch(r"(!?)(\w+)", self.reset or "")
        if single and any(r["kind"].startswith(("$adff", "$aldff", "$dffsr")) for r in info["registers"]):
            self.held = f"{self.at} or {'negedge' if single[1] else 'posedge'} {single[2]}"
        else:
            self.held = self.at
        self.lines, self.rules, self.found, self.taken = [], [], [], set()
        # Such an input may drop pending requests where only a convention holds them.
        self.flush = " || ".join(n for n, w in self.inputs.items() if w == 1 and
                                 re.fullmatch(r"(.*_)?(flush|clear|clr|abort|kill|cancel|squash|soft_?reset|soft_?rst|srst)\w{0,12}(_i)?", n, re.I)
                                 and n not in (self.reset or ""))

    def find_clock(self):
        info = self.c.info
        if info["clock"]:
            return info["clock"]["name"], info["clock"]["edge"]
        clocks = {(e["clock"]["name"], e["clock"]["edge"]) for e in info["events"]}
        resets = {(n, e) for n, e in clocks if re.search(r"rst|reset|clr|clear", n, re.I)}
        clocks -= resets
        if len(clocks) != 1:
            raise Unsupported("no single clock")
        name, edge = clocks.pop()
        if name not in self.inputs:
            raise Unsupported("the clock is not a port")
        return name, edge

    def find_reset(self):
        """The condition under which the design is in reset, as text, or None."""
        names = {r["id"]: r["name"] for r in self.c.info["inputs"]}
        prover = Prover(self.c) if self.c.bindings["next"] else None
        best = [(names[i], v) for b in (beginnings(self.c, Explorer(self.c).starts, prover.next) if prover else ()) for i, v in b.start
                if i in names and re.search(r"rst|reset|clr|clear", names[i], re.I)]
        if not best:
            for n, w in self.inputs.items():
                if w == 1 and re.fullmatch(r"(?:[a-z]{1,3}_)?(?:a|s|h|p|sys_?|clk_?)?(rst|reset|resetn|rstn|areset|aresetn)(_?(n|ni|i|in|n_i|sync|b))?", n, re.I):
                    best = [(n, int(not re.search(r"(n|ni|n_i|_b)$", n, re.I)))]
                    break
        if not best:
            return None
        return " || ".join(n if v else f"!{n}" for n, v in best)

    def unruled(self, names):
        """Inputs that no rule mentions, so that nothing is assumed about them."""
        text = " ".join(self.lines + [r.must for r in self.rules])
        used = {*re.findall(r"[A-Za-z_]\w*", text), self.clock}
        return [n for n in names or () if n not in used]

    # Building blocks

    def register(self, name, value, width=1, clear=True, flush=False):
        size = f"[{width-1}:0] " if width > 1 else ""
        # The reset stands alone, as an asynchronous reset has to.
        held = "".join(f"if ({x}) {name} <= 0; else " for x in (self.reset, flush and self.flush) if x and clear)
        begin = " = 0" if clear else ""
        self.lines.append(f"  reg {size}{name}{begin}; always @({self.held if self.reset and clear else self.at}) {held}{name} <= {value};")
        return name

    def rule(self, name, must, says, standard, design):
        self.rules.append(Rule(name, must, says, standard, design))

    def handshake(self, label, valid, ready, payload, standard, quiet=False):
        """A request stays, with the same contents, until it is accepted."""
        design = valid in self.outputs
        self.taken |= {valid, ready, *payload}
        wait = self.register(f"{label}_waits", f"{valid} && !{ready}", flush=not standard)
        if self.flush and not standard:
            wait = f"({wait} && !({self.flush}))"
        self.rule(f"{label}_stays", f"!{wait} || {valid}", f"{valid} stays 1 until {ready} is 1", standard, design)
        for p in payload:
            before = self.register(f"{p}_before", p, self.width[p], False)
            self.rule(f"{p}_stable", f"!{wait} || {p} == {before}", f"{p} does not change while {valid} waits for {ready}", standard, design)
        if quiet and self.reset:
            after = f"{label}_after_reset"
            self.lines.append(f"  reg {after} = 0; always @({self.at}) {after} <= {self.reset};")
            self.rule(f"{label}_quiet", f"!{after} || !{valid}", f"{valid} is 0 in the cycle after a reset", standard, design)

    def count(self, name, up, down, flush=False):
        """Open transactions. A counter never passes its largest value: the surroundings stop before."""
        self.register(name, f"{name} + (({up}) ? {COUNT}'d1 : {COUNT}'d0) - (({down}) ? {COUNT}'d1 : {COUNT}'d0)", COUNT, flush=flush)
        self.lines.append(f"  always @({self.at}) assume ({name} < {(1 << COUNT)-2});")
        return name

    # Recognition

    def port(self, *names):
        """The port with one of the names, ignoring case."""
        table = {n.lower(): n for n in self.width}
        return next((table[n.lower()] for n in names if n.lower() in table), None)

    def axi(self):
        for name in [n for n in self.width if re.search(r"awvalid|arvalid", n, re.I)]:
            m = re.fullmatch(r"(.*?)a([wr])valid(.*)", name, re.I)
            pre, post = m[1], m[3]
            key = (pre.lower(), post.lower())
            if any(f[1] == key for f in self.found):
                continue
            def get(x):
                flip = {"_i": "_o", "_o": "_i"}.get(post.lower())
                return self.port(pre+x+post, *([pre+x+flip] if flip else []))
            channels = {ch: (get(ch+"valid"), get(ch+"ready")) for ch in AXI}
            channels = {ch: x for ch, x in channels.items() if all(x)}
            if not channels or any(self.width[n] != 1 for x in channels.values() for n in x):
                continue
            label = re.sub(r"\W|_+$", "", pre+post.strip("_")).strip("_") or "axi"
            self.found.append(("AXI", key, label))
            for ch, (valid, ready) in channels.items():
                payload = [p for p in map(get, (ch+x for x in AXI[ch].split())) if p and (p in self.outputs) == (valid in self.outputs)]
                self.handshake(f"{label}_{ch}", valid, ready, payload, True, ch in ("aw", "w", "b", "ar", "r"))
            fire = lambda ch: "{} && {}".format(*channels[ch])
            # The standard forbids paths without a register from inputs to outputs, so an
            # answer follows its request. The design gets the benefit of the doubt: it may
            # answer in the same cycle. From the surroundings the standard is assumed.
            soon = lambda valid, x: f" || {x}" if valid in self.outputs else ""
            late = lambda valid: ", at the latest in the same cycle" if valid in self.outputs else " in an earlier cycle"
            wlast, rlast = get("wlast"), get("rlast")
            if {"aw", "w", "b"} <= channels.keys():
                a = self.count(f"{label}_writes", fire("aw"), fire("b"))
                if wlast in self.inputs and get("awlen"):
                    checked = False     # Whether the surroundings end each burst at the right word is not checked.
                else:
                    checked = True
                last = fire("w") + (f" && {wlast}" if wlast else "")
                w = self.count(f"{label}_data", last, fire("b"))
                valid = channels["b"][0]
                if checked:
                    self.rule(f"{label}_b_answers", f"!{valid} || ({a} != 0{soon(valid, fire('aw'))}) && ({w} != 0{soon(valid, last)})",
                          f"{valid} only answers a write whose address and data were accepted{late(valid)}",
                          True, valid in self.outputs)
            if {"ar", "r"} <= channels.keys():
                r = self.count(f"{label}_reads", fire("ar"), fire("r") + (f" && {rlast}" if rlast else ""))
                valid = channels["r"][0]
                self.rule(f"{label}_r_answers", f"!{valid} || {r} != 0{soon(valid, fire('ar'))}",
                          f"{valid} only answers a read whose address was accepted{late(valid)}", True, valid in self.outputs)

    def streams(self):
        for name in list(self.width):
            m = re.fullmatch(r"(.*?)(valid|vld|val)(.*)", name, re.I)
            if not m or name in self.taken or self.width[name] != 1:
                continue
            pre, word, post = m.groups()
            other = {"valid": ("ready", "rdy"), "vld": ("rdy", "ready"), "val": ("rdy", "ready")}[word.lower()]
            flips = {"_i": "_o", "_o": "_i", "i": "o", "o": "i"}
            ends = [post] + [post[:-len(a)]+b for a, b in flips.items() if post.lower().endswith(a)]
            starts = [pre] + [b+pre[len(a):] for a, b in {"i_": "o_", "o_": "i_"}.items() if pre.lower().startswith(a)]
            ready = next((r for s in starts for e in ends for o in other for r in [self.port(s+o+e)]
                          if r and (r in self.outputs) != (name in self.outputs)), None)
            if not ready or self.width[ready] != 1 or ready in self.taken:
                continue
            stream = pre.lower().endswith("t")
            payload = []
            for p in self.width:
                if p in (name, ready) or (p in self.outputs) != (name in self.outputs) or p in self.taken:
                    continue
                if (pre or post) and p.lower().startswith(pre.lower()) and p.lower().endswith(post.lower()) or not pre and not post:
                    inner = p[len(pre):len(p)-len(post) if post else None]
                    if PAYLOAD.fullmatch(inner.strip("_")):
                        payload.append(p)
            name_ = pre[:-1] if stream else pre
            label = re.sub(r"_+", "_", (name_+post).strip("_")) or "stream"
            self.found.append(("AXI-Stream" if stream else "valid/ready", (pre.lower(), post.lower()), label))
            self.handshake(label, name, ready, payload, stream, stream)

    def wishbone(self):
        for cyc in [n for n in self.width if re.search(r"(^|_)cyc(_|$)", n, re.I)]:
            m = re.fullmatch(r"(.*?)cyc(.*)", cyc, re.I)
            pre, post = m[1], m[2]
            flip = {"_i": "_o", "_o": "_i"}.get(post.lower(), post)
            swap = {"i_": "o_", "o_": "i_"}.get(pre.lower()[:2])
            back = (swap + pre[2:]) if swap else pre
            get = lambda x: self.port(pre+x+post)
            answer = lambda x: self.port(back+x+flip, pre+x+flip, back+x+post)
            stb, ack, stall = get("stb"), answer("ack"), answer("stall")
            err, rty = answer("err"), answer("rty")
            if not stb or not ack or (ack in self.outputs) == (cyc in self.outputs) or any(self.width[x] != 1 for x in (cyc, stb, ack)):
                continue
            label = re.sub(r"_+", "_", (pre+post).strip("_")) or "wb"
            self.found.append(("Wishbone", (pre.lower(), post.lower()), label))
            self.taken |= {cyc, stb, ack}
            master, ends = cyc in self.outputs, " || ".join(x for x in (ack, err, rty) if x)
            request = [p for p in (get(x) for x in ("we", "adr", "addr", "sel")) if p]
            data = next((p for p in (self.port(pre+"dat"+post), self.port(pre+"data"+post)) if p and (p in self.outputs) == master), None)
            if stall and self.width[stall] == 1:
                wait = self.register(f"{label}_waits", f"{cyc} && {stb} && {stall}")
                self.rule(f"{label}_stb_in_cyc", f"!{stb} || {cyc}", f"{stb} is 1 only while {cyc} is 1", True, master)
                self.rule(f"{label}_stays", f"!{wait} || !{cyc} || {stb}", f"{stb} stays 1 while {stall} is 1", True, master)
                open_ = f"{label}_open"
                reset = f"if ({self.reset}) {open_} <= 0; else " if self.reset else ""
                self.lines.append(f"  reg [{COUNT-1}:0] {open_} = 0; always @({self.held if self.reset else self.at}) {reset}if (!{cyc}) {open_} <= 0; else "
                                  f"{open_} <= {open_} + (({stb} && !{stall}) ? {COUNT}'d1 : {COUNT}'d0) - (({ends}) ? {COUNT}'d1 : {COUNT}'d0);")
                self.lines.append(f"  always @({self.at}) assume ({open_} < {(1 << COUNT)-2});")
                self.rule(f"{label}_answers", f"!{cyc} || !({ends}) || {open_} != 0 || {stb} && !{stall}", f"{ack} only answers an accepted request", True, not master)
            else:
                wait = self.register(f"{label}_waits", f"{cyc} && {stb} && !({ends})")
                self.rule(f"{label}_answers", f"!({ends}) || {cyc} && {stb} || {wait}", f"{ack} only answers a request", True, not master)
                if master:
                    self.rule(f"{label}_stays", f"!{wait} || !{cyc} || {stb}", f"{stb} stays 1 until the answer, or {cyc} falls", True, True)
                else:       # A slave may answer in a later cycle. Only pipelined slaves have to notice an abandoned request.
                    self.rule(f"{label}_stays", f"!{wait} || {cyc} && {stb}", f"{cyc} and {stb} stay 1 until the answer", True, False)
            for p in request:
                before = self.register(f"{label}_{p}_before", p, self.width[p], False)
                self.rule(f"{label}_{p}_stable", f"!{wait} || !({cyc} && {stb}) || {p} == {before}", f"{p} does not change during a request", True, master)
            we = get("we")
            if data and we:
                before = self.register(f"{label}_{data}_before", data, self.width[data], False)
                self.rule(f"{label}_{data}_stable", f"!{wait} || !({cyc} && {stb} && {we}) || {data} == {before}", f"{data} does not change during a write", True, master)

    def apb(self):
        for sel in [n for n in self.width if re.search(r"psel", n, re.I)]:
            m = re.fullmatch(r"(.*?)psel(.*)", sel, re.I)
            flip = {"_i": "_o", "_o": "_i"}.get(m[2].lower(), m[2])
            get = lambda x: self.port(m[1]+x+m[2])
            enable, ready = get("penable"), self.port(m[1]+"pready"+flip, m[1]+"pready"+m[2])
            if not enable or self.width[sel] != 1 or self.width[enable] != 1:
                continue
            label = re.sub(r"_+", "_", (m[1]+m[2]).strip("_")) or "apb"
            self.found.append(("APB", (m[1].lower(), m[2].lower()), label))
            self.taken |= {sel, enable}
            master, done = sel in self.outputs, ready or "1'b1"
            setup = self.register(f"{label}_setup", f"{sel} && !{enable}")
            wait = self.register(f"{label}_waits", f"{sel} && {enable} && !({done})")
            self.rule(f"{label}_access", f"!{setup} || {sel} && {enable}", f"{enable} follows one cycle after {sel}", True, master)
            self.rule(f"{label}_waits_on", f"!{wait} || {sel} && {enable}", f"{sel} and {enable} stay 1 until the answer", True, master)
            self.rule(f"{label}_begin", f"!{enable} || {setup} || {wait}", f"{enable} is 1 only after a setup cycle", True, master)
            for p in [x for x in map(get, ("paddr", "pwrite", "pwdata", "pstrb", "pprot")) if x]:
                before = self.register(f"{label}_{p}_before", p, self.width[p], False)
                more = f" || !{get('pwrite')}" if p.lower().endswith(("pwdata"+m[2]).lower()) and get("pwrite") else ""
                self.rule(f"{label}_{p}_stable", f"!({setup} || {wait}){more} || {p} == {before}", f"{p} does not change during a transfer", True, master)

    def fifo(self):
        one = lambda *names: next((n for n in map(self.port, names) if n and self.width[n] == 1), None)
        def pick(table, bank):
            for x in table:
                p = one(x, x+"_i", "i_"+x, x+"_o", "o_"+x)
                if p and p in bank:
                    return p
        full, empty = pick(("full", "fifo_full", "wfull", "wr_full"), self.outputs), pick(("empty", "fifo_empty", "rempty", "rd_empty"), self.outputs)
        flags = {}
        for low, plain in (("full_n", full), ("empty_n", empty)):
            # Some designs say the opposite.
            other = plain is None and pick((low, low.replace("_n", "_neg"), f"not_{low[:-2]}"), self.outputs)
            flags[low] = plain or (f"(!{other})" if other else None)
        full, empty = flags["full_n"], flags["empty_n"]
        push = pick(("push", "wr_en", "wren", "wr", "we", "write", "enq", "wr_valid", "fifo_wr", "w_en", "wen", "winc", "write_en"), self.inputs)
        pop = pick(("pop", "rd_en", "rden", "rd", "re", "read", "deq", "rd_ready", "fifo_rd", "r_en", "ren", "rinc", "read_en"), self.inputs)
        if not (full and empty and push and pop):
            return
        self.found.append(("FIFO", ("", ""), "fifo"))
        self.lines.append(f"  always @({self.at}) assume (!({push} && {full}) && !({pop} && {empty}));")
        note = f", if nobody sets {push} while full or {pop} while empty"
        n = self.count("fifo_words", f"{push} && !{full}", f"{pop} && !{empty}", True)
        self.rule("fifo_not_both", f"!({full} && {empty})", f"{full} and {empty} are never both 1{note}", False, True)
        self.rule("fifo_no_phantom", f"{empty} || {n} != 0", f"{empty} is 1 whenever every word that entered has left{note}", False, True)
        self.rule("fifo_full_has_words", f"!{full} || {n} != 0", f"{full} is 1 only if words are inside{note}", False, True)

    def recognize(self):
        self.axi()
        self.wishbone()
        self.apb()
        self.streams()
        self.fifo()
        return [r for r in self.rules if r.design]

    def source(self):
        """The checker module."""
        size = lambda w: f"[{w-1}:0] " if w > 1 else ""
        ports = [f"input {size(w)}{n}" for n, w in self.inputs.items()] + [f"output {size(w)}{n}" for n, w in self.outputs.items()]
        params = "#(" + ", ".join(f".{ident(k)}({int(v)})" for k, v in self.params.items()) + ") " if self.params else ""
        out = [f"// Written by verilog2lean.interfaces for module {self.top}.",
               "// Interfaces: " + ", ".join(f"{kind} {label}" for kind, _, label in self.found),
               f"module {self.top}_rules ({', '.join(ports)});",
               f"  {self.top} {params}dut ({', '.join(f'.{n}({n})' for n in self.width)});", *self.lines]
        guard = f"if (!({self.reset})) " if self.reset else ""
        for r in self.rules:
            out.append(f"  // {r.says}")
            if r.design:
                out.append(f"  always @({self.at}) {guard}{r.name}: assert ({r.must});")
            else:
                out.append(f"  always @({self.at}) {guard}assume ({r.must});")
        return "\n".join(out + ["endmodule"]) + "\n"


def relabel(rules, checks):
    """Find the assertion of each rule after sv2v, which drops the names but keeps the order. The checker comes last."""
    line = lambda x: int(re.search(r":(\d+)", x["src"] or "")[1])
    if all(r.check in {x["output"] for x in checks} for r in rules if r.design):
        return
    try:
        last = sorted(checks, key=line)[-len(rules):]
    except TypeError:
        return
    if len({x["src"].split(":")[0] for x in last}) == 1 and [x["flavor"] for x in last] == ["assert" if r.design else "assume" for r in rules]:
        for r, x in zip(rules, last):
            r.check = x["output"]


def build(files, top, params, defines, checker_path, options=None, timeout=120):
    """Write the checker and translate it with the design. Returns circuit, metadata and rules."""
    first, _ = automatic(files, top, params, defines, options=options, timeout=timeout)
    checker = Checker(first, top, params, files)
    rules = checker.recognize()
    if not rules:
        return None, None, checker
    checker_path.parent.mkdir(parents=True, exist_ok=True)
    checker_path.write_text(checker.source())
    c, meta = automatic([*files, str(checker_path)], f"{top}_rules", {}, defines, options=options, timeout=timeout)
    relabel(checker.rules, c.info["checks"])
    return c, meta, checker


def main():
    from .__main__ import save
    from .invariants import check
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("files", nargs="+")
    parser.add_argument("--top", required=True)
    parser.add_argument("--out", type=Path, required=True, help="Lean model of the design inside its checker")
    parser.add_argument("-P", "--param", action="append", default=[])
    parser.add_argument("-D", "--define", action="append", default=[])
    parser.add_argument("-I", "--incdir", action="append", default=[])
    parser.add_argument("--timeout", type=int, default=600)
    args = parser.parse_args()
    params = {k: int(v, 0) for k, v in (x.split("=", 1) for x in args.param)}
    rules_file = args.out.with_name(f"{args.top}_rules.sv")
    try:
        c, meta, checker = build(args.files, args.top, params, args.define, rules_file, Options(incdirs=tuple(args.incdir)))
        if c is None:
            seen = ", ".join(f"{kind} {label}" for kind, _, label in checker.found)
            raise Unsupported("no rule for the design to obey" + (f"; seen: {seen}" if seen else ": no interface recognized"))
        save(c, meta, args.out)
        result = check(args.out, args.out.with_name(args.out.stem + "Proof.lean"), args.timeout)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as e:
        parser.exit(1, f"Interface check failed: {e}\n")
    proved = {r["assertion"] for r in result["claims"] if r["kind"] != "failure"}
    failed = {x["assertion"]: x for x in result["failures"]}
    print(f"Checker: {rules_file}")
    print("Interfaces: " + ", ".join(f"{kind} {label}" for kind, _, label in checker.found))
    rows = []
    for r in checker.rules:
        if r.design:
            key = r.check
            state = "proved" if key in proved else "FAILS" if key in failed else "open"
            rows.append(dict(rule=r.name, says=r.says, standard=r.standard, status=state))
            print(f"  {state:7} {r.says}" + ("" if r.standard else " (convention)")
                  + (f", see sample {failed[key]['failing_sample']} of its run" if key in failed else ""))
            if key in failed:
                x, free = failed[key], checker.unruled(failed[key]["reads"])
                print(f"          Icarus Verilog on the source: {x['simulator']['status']}, test bench {x['test_bench']}"
                      + (f"\n          Nothing is assumed about: {', '.join(free)}" if free else ""))
    args.out.with_name(args.out.stem + "Rules.json").write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    main()
