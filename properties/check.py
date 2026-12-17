"""Infer and prove one-edge assertions over the Verilog2Lean circuit model."""
import argparse
from dataclasses import dataclass, asdict
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

from verilog2lean.frontend import elaborate, digest, ident
from verilog2lean.lower import Circuit, Unsupported, param
from verilog2lean.prove import unfold, contract_object
from .english import english, parse_english

NAME = r"[A-Za-z_][A-Za-z0-9_]*"
LITERAL = r"([1-9][0-9]*)'([bdh])([A-Fa-f0-9]+)"
HEADER = (rf"(?:({NAME})\s*:\s*)?assert\s+property\s*\(\s*@\s*\(\s*"
          rf"(posedge|negedge)\s+({NAME})\s*\)\s*(.+?)\s*(\|=>|\|->)\s*(.+?)\s*\)")


@dataclass(frozen=True)
class Atom:
    name: str
    value: int


@dataclass(frozen=True)
class Assertion:
    label: str
    trigger: tuple[Atom, ...]
    following: bool
    output: str
    mode: str
    rhs: int | str


def literal(text, width):
    match = re.fullmatch(LITERAL, text)
    if not match or int(match[1]) != width:
        raise Unsupported(f"require explicit {width}-bit unsigned literal: {text!r}")
    value = int(match[3], {"b": 2, "h": 16, "d": 10}[match[2]])
    if value >= 2**width:
        raise Unsupported("truncating literal")
    return value


class Interface:
    def __init__(self, c):
        clk = c.info["clock"]
        if clk is None or c.events or c.info["choices"]:
            raise Unsupported("a deterministic single-clock model is required")
        self.clock = ident(clk["name"])
        self.edge = {"rising": "posedge", "falling": "negedge"}[clk["edge"]]
        self.inputs = {p["name"]: p for p in c.info["inputs"] if p["name"] != self.clock}
        self.outputs = {p["name"]: p for p in c.info["outputs"]}
        self.net = c
        bit, = c.module["ports"][self.clock]["bits"]
        if (any(bit in c.module["ports"][name]["bits"] for name in self.outputs)
                or any(bit in bits for cell in c.module["cells"].values()
                       for pin, bits in cell["connections"].items() if pin != "CLK")):
            raise Unsupported("clock used as data")

    def signal(self, name, *, output=False):
        ident(name)
        if name in self.outputs:
            return self.outputs[name]
        if not output and name in self.inputs:
            return self.inputs[name]
        raise Unsupported(f"unexpected {'output' if output else 'reference'} {name}")

    def atom(self, text):
        short = re.fullmatch(rf"(!?)\s*({NAME})", text)
        if short:
            name = short[2]
            if self.signal(name)["width"] != 1:
                raise Unsupported("negation and bare names require one bit")
            return Atom(name, int(not short[1]))
        eq = re.fullmatch(rf"({NAME})\s*==\s*(.+)", text)
        if not eq:
            raise Unsupported(f"unsupported sampled condition {text!r}")
        return Atom(eq[1], literal(eq[2], self.signal(eq[1])["width"]))

    def parse(self, source):
        raw = re.sub(r"//[^\n\r]*", "", source).strip()
        if not raw.endswith(";"):
            raise Unsupported("require at least one assertion with final semicolon")
        labels, result = set(), []
        for num, statement in enumerate(raw[:-1].split(";"), 1):
            h = re.fullmatch(HEADER, statement.strip(), re.S)
            if not h:
                raise Unsupported(f"unsupported SVA statement {num}")
            title, edge, clk, guard, op, cons = h.groups()
            title = title or f"check_{num}"
            if title in labels:
                raise Unsupported("duplicate label")
            labels.add(title)
            if (edge, clk) != (self.edge, self.clock):
                raise Unsupported("clock event differs from circuit")
            conditions = () if guard == "1'b1" else tuple(
                self.atom(t.strip()) for t in guard.split("&&"))
            if len(set(a.name for a in conditions)) != len(conditions):
                raise Unsupported("duplicate or contradictory guard")
            following = op == "|=>"
            stable = re.fullmatch(rf"\$stable\s*\(\s*({NAME})\s*\)", cons)
            eq = re.fullmatch(rf"({NAME})\s*==\s*(.+)", cons)
            if stable:
                out, mode, rhs = stable[1], "stable", stable[1]
            elif eq and (past := re.fullmatch(rf"\$past\s*\(\s*({NAME})\s*\)", eq[2])):
                out, mode, rhs = eq[1], "past", past[1]
            elif eq and re.fullmatch(NAME, eq[2]):
                out, mode, rhs = eq[1], "current", eq[2]
            else:
                a = self.atom(cons)
                out, mode, rhs = a.name, "literal", a.value
            out_width = self.signal(out, output=True)["width"]
            if mode != "literal" and self.signal(rhs)["width"] != out_width:
                raise Unsupported("width mismatch")
            if not following and mode in ("stable", "past"):
                raise Unsupported("history requires nonoverlap")
            if mode == "current" and rhs == out:
                raise Unsupported("reflexive equality")
            result.append(Assertion(title, conditions, following, out, mode, rhs))
        return result

    def render(self, p):
        def show(atom):
            return f"{atom.name} == {self.signal(atom.name)['width']}'d{atom.value}"
        guard = " && ".join(map(show, p.trigger)) or "1'b1"
        cons = {"stable": f"$stable({p.output})", "past": f"{p.output} == $past({p.rhs})",
                "current": f"{p.output} == {p.rhs}"}.get(p.mode)
        if cons is None:
            cons = show(Atom(p.output, p.rhs))
        op = "|=>" if p.following else "|->"
        return (f"{p.label}: assert property (@({self.edge} {self.clock}) "
                f"{guard} {op} {cons});")

    def discover(self):
        """Infer independent goals only. No mined fact becomes an assumption."""
        m = self.net.module
        port_bits = {k: v["bits"] for k, v in m["ports"].items()}
        def port(bits, choices):
            return next((name for name in choices if port_bits[name] == bits), None)
        result = []
        skipped = []
        def add(trigger, out, mode, rhs, kind):
            if len(set(a.name for a in trigger)) < len(trigger):
                skipped.append(f"{out}: shared enable and reset")
                return
            label = f"{kind}_{out}"
            result.append(Assertion(label, tuple(trigger), True, out, mode, rhs))
        for r in self.net.info["registers"]:
            cell = m["cells"][r["cell"]]
            wires = cell["connections"]
            out = port(wires["Q"], self.outputs)
            if not out:
                skipped.append(f"{r['name']}: no complete Q port")
                continue
            def condition(key):
                if key not in wires:
                    return []
                name = port(wires[key], self.inputs)
                if not name:
                    return None
                return [Atom(name, param(cell, key+"_POLARITY"))]
            def invert(atoms):
                return [Atom(a.name, 1-a.value) for a in atoms]
            reset, en = condition("SRST"), condition("EN")
            ce_first = cell["type"] == "$sdffce"
            if reset and (not ce_first or en is not None):
                trigger = en + reset if ce_first else reset
                add(trigger, out, "literal", param(cell, "SRST_VALUE"), "reset")
            if en and (ce_first or reset is not None):
                trigger = invert(en) if ce_first else invert(reset) + invert(en)
                add(trigger, out, "stable", out, "hold")
            if en is None or reset is None:
                skipped.append(f"{out}: internal enable or reset")
                continue
            data = port(wires["D"], self.inputs)
            if data:
                add(invert(reset)+en, out, "past", data, "capture")
            else:
                skipped.append(f"{out}: internal D")
        if not result:
            raise Unsupported("no structural candidates, supply a contract")
        return result, skipped

    def goals(self, p, k, attempt=None):
        """Emit typed conditions using IDs, never user strings in Lean code."""
        def read(name, now=False):
            row = self.signal(name)
            suffix = "'" if now else ""
            idx = f"{row['width']} {row['id']}"
            if name in self.inputs:
                return f"_i{suffix} {idx}"
            return f"design.compiledObserve _s{suffix} _i{suffix} {idx}"
        def witness(atoms, inputs):
            env = "zeros"
            for atom in atoms:
                if (atom.name in self.inputs) != inputs:
                    continue
                row = self.signal(atom.name)
                if not inputs:
                    bits = self.net.module["ports"][atom.name]["bits"]
                    row = next((r for r in self.net.info["registers"]
                                if self.net.module["cells"][r["cell"]]["connections"]["Q"] == bits), None)
                    if not row:
                        raise Unsupported("output guard requires a direct register")
                env = f"(write {env} {row['width']} {row['id']} {atom.value})"
            return env
        lhs = read(p.output, now=True)
        rhs = str(p.rhs) if p.mode == "literal" else read(p.rhs, now=p.mode == "current")
        pred = " ∧ ".join(f"{read(a.name)} = {a.value}" for a in p.trigger) or "True"
        delay = "following" if p.following else "same"
        args = "s i j h" if p.following else "s i h"
        simp = unfold(self.net)
        pre, post = f"sample_{k}", f"effect_{k}"
        definitions = f"""
def {pre} (_s _i : Env) : Prop := {pred}
def {post} (_s _i _s' _i' : Env) : Prop := {lhs} = {rhs}

"""
        if attempt is not None:
            if not isinstance(attempt, dict) or set(attempt) != set(self.inputs):
                raise Unsupported("the first-edge assignment must list every non-clock input")
            if any(type(x) is not int or not 0 <= x < 2**self.inputs[n]["width"]
                   for n, x in attempt.items()):
                raise Unsupported("each input must be an in-range unsigned integer")
            init = witness([Atom(n, v) for n, v in attempt.items()], True)
            return definitions+f"""
theorem notAlways_{k} : ¬ Holds design .{delay} {pre} {post} := by
  intro h
  have fire : {pre} zeros {init} := by
    simp [{pre}, Netlist.observe_correct, {simp}, zeros]
  have bad := h zeros (fun _ => {init}) 0 fire
  simp [{post}, offset, Netlist.compiledStateAt, Netlist.observe_correct,
    Netlist.step_correct, {simp}, zeros] at bad
#print axioms notAlways_{k}
""", [f"notAlways_{k}"]
        conclusion = f"always_{k}"
        formula = definitions+f"""
theorem {conclusion} : Holds design .{delay} {pre} {post} := by
  apply {delay}
  intro {args}
  simp [{pre}, {post}, Netlist.observe_correct, Netlist.step_correct, {simp}] at h ⊢
  all_goals simp_all [BitVec.ofBool]

#print axioms {conclusion}
"""
        inp, state = witness(p.trigger, True), witness(p.trigger, False)
        if state == "zeros":
            cover = f"canEnable_{k}"
            proof = f"""
theorem {cover} : CanEnable design {pre} := by
  apply fromInputs _ _ {inp}
  intro s
  simp [{pre}, write]
"""
        else:
            cover = f"fires_{k}"
            proof = f"""
theorem {cover} : Fires design {pre} := by
  refine ⟨{state}, fun _ => {inp}, 0, ?_⟩
  simp [{pre}, Netlist.compiledStateAt, Netlist.observe_correct, {simp}]
"""
        return formula+proof+f"#print axioms {cover}\n", [conclusion, cover]


def emit(interface, props, attempt=None):
    base = interface.net.emit()
    semantics = Path(__file__).with_name("Temporal.lean").read_text()
    start = "import Verilog2Lean.Netlist\n"
    if not semantics.startswith(start):
        raise Unsupported("unexpected library import")
    pieces = [base, semantics[len(start):], """
open Verilog2Lean.Sampled
namespace Generated
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
"""]
    expected = ["compiled_trace"]
    for k, p in enumerate(props, 1):
        code, names = interface.goals(p, k, attempt)
        pieces.append(code)
        expected.extend(names)
    return "".join(pieces)+"end Generated\n", expected


def audit(log, expected):
    audits = re.findall(
        r"^'Generated\.(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
        log, re.MULTILINE)
    extra = {x.strip() for _, deps in audits for x in deps.split(",") if x.strip()}
    extra -= {"propext", "Classical.choice", "Quot.sound"}
    names = [n for n, _ in audits]
    return {"audited": names, "unexpected_axioms": sorted(extra),
            "audit_pass": not extra and sorted(names) == sorted(expected)}


def prove(files, top, contract, dest, timeout=180, params=None, refute=None, *, controlled=False):
    dest.mkdir(parents=True, exist_ok=True)
    paths = [dest / name for name in ("report.json", "Check.lean", "normalized.sva", "lean.log",
                                        "normalized.english")]
    inputs = {p.resolve() for p in files}
    if contract:
        inputs.add(contract.resolve())
    if refute:
        inputs.add(refute.resolve())
    if len({p.resolve() for p in paths} - inputs) != len(paths) or any(p.is_symlink() for p in paths):
        raise Unsupported("artifacts must be distinct from inputs")
    report, lean, sva, log, prose = paths
    result = {"status": "unresolved", "tokens": None}
    start = time.monotonic()
    try:
        for p in paths:
            p.unlink(missing_ok=True)
        report.write_text(json.dumps(result)+"\n")
        m, meta = elaborate(files, top, params or {}, [])
        c = Circuit(m).build()
        intf = Interface(c)
        if contract is None:
            if controlled:
                raise Unsupported("English mode requires an explicit contract")
            props, skipped = intf.discover()
            result.update(discovery_skips=skipped, language="inferred")
        else:
            raw = contract.read_bytes()
            props = parse_english(intf, raw.decode()) if controlled else intf.parse(raw.decode())
            result.update(contract_sha256=digest(raw), language="english" if controlled else "sva")
        normalized = "\n".join(map(intf.render, props))+"\n"
        if intf.parse(normalized) != props:
            raise Unsupported("canonical property round trip failed")
        text = english(intf, props)
        if parse_english(intf, text) != props:
            raise Unsupported("English property round trip failed")
        sva.write_text(normalized)
        prose.write_text(text)
        result.update(english_sha256=digest(text.encode()))
        attempt = None
        if refute is not None:
            if contract is None or len(props) != 1:
                raise Unsupported("give exactly one explicit assertion for refutation")
            assignment = refute.read_bytes()
            attempt = json.loads(assignment, object_pairs_hook=contract_object)
            if not isinstance(attempt, dict):
                raise Unsupported("first-edge assignment must be a JSON object")
            result.update(assignment=attempt, assignment_sha256=digest(assignment))
        code, expected = emit(intf, props, attempt)
        lean.write_text(code)
        result.update(frontend=meta, ports={"inputs": c.info["inputs"], "outputs": c.info["outputs"]},
                      assertions=[asdict(p) for p in props], expected=expected,
                      proof_sha256=digest(code.encode()), model_sha256=digest(c.emit().encode()),
                      normalized_sha256=digest(normalized.encode()))
        env = dict(os.environ, LEAN_PATH=str(Path(".lake/build/lib/lean").absolute()))
        proc = subprocess.run(["lean", "-DwarningAsError=true", str(lean)], env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        log.write_text(proc.stdout)
        result.update(audit(proc.stdout, expected), lean_exit=proc.returncode)
        if proc.returncode or not result["audit_pass"]:
            raise Unsupported(f"unresolved assertions, see {log}")
        result["status"] = "checked" if attempt is None else "refuted"
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        result["error"] = str(exc)
        raise
    finally:
        result.update(seconds=time.monotonic()-start,
                      peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        report.write_text(json.dumps(result, indent=2)+"\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    parser.add_argument("--top", required=True)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--contract", type=Path, help="strict sampled SVA sidecar")
    source.add_argument("--english", type=Path, help="controlled English rule file")
    parser.add_argument("--out", type=Path, required=True, help="generated artifact directory")
    parser.add_argument("--refute", type=Path, help="prove negation via supplied first-edge input JSON")
    parser.add_argument("--timeout", type=int, default=180)
    parser.add_argument("-P", action="append", default=[], metavar="NAME=VALUE")
    args = parser.parse_args()
    try:
        params = {}
        for binding in args.P:
            key, value = binding.split("=", 1)
            if key in params:
                raise Unsupported("duplicate parameter")
            params[ident(key)] = int(value, 0)
        result = prove(args.files, args.top, args.contract or args.english, args.out, args.timeout,
                       params, args.refute, controlled=args.english is not None)
        if result["status"] == "refuted":
            print("Lean checked the negation of the supplied assertion")
        else:
            print(f"{len(result['assertions'])} sampled assertions and guard witnesses checked")
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"Sampled proof failed: {exc}\n")
