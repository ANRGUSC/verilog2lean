"""Propose an expression tree. Lean must recover the entire source exactly."""
import json
import re
from pathlib import Path

from verilog2lean.expr import Unsupported
from verilog2lean.prove import unfold, lookup


def parse_term(rhs):
    symbols = {"+": "add", "-": "sub", "xor": "bitXor", "and": "bitAnd", "or": "bitOr"}
    tokens = iter(re.findall(r"[a-z]+|[^ a-z]", rhs))

    def term(depth=0):
        t = next(tokens, None)
        if t in ("a", "b"):
            return "." + t
        if t != "(" or depth >= 32:
            raise Unsupported("expected a, b or a parenthesized binary operation")
        lhs = term(depth + 1)
        op = symbols.get(next(tokens, None))
        if not op:
            raise Unsupported("unknown canonical operator")
        rhs = term(depth + 1)
        if next(tokens, None) != ")":
            raise Unsupported("expected closing parenthesis")
        return f"(.bin .{op} {lhs} {rhs})"

    ast = term()
    if next(tokens, None) is not None:
        raise Unsupported("trailing expression tokens")
    return ast


def certificate(source, top, c):
    # This is only a proposal. A missed declaration, whitespace change or
    # misparsed operator fails the Lean rendering equality below.
    text = source.decode("ascii")
    widths = re.findall(r"unsigned\(([0-9]+) downto 0\)", text)
    rhs = re.findall(r"y <= ([^;]+);", text)
    if len(widths) != 2 or widths[0] != widths[1] or len(rhs) != 1:
        raise Unsupported("canonical source requires matching unsigned ports and one assignment")
    width = int(widths[0]) + 1
    ast = parse_term(rhs[0])
    clocked = "rising_edge(clk)" in text
    expected = {"a": width, "b": width}
    if clocked:
        expected["clk"] = 1
    if ({p["name"]: p["width"] for p in c.info["inputs"]} != expected or
            len(c.info["outputs"]) != 1 or c.info["choices"] or c.info["events"] or
            c.info["clock"] != ({"name": "clk", "edge": "rising"} if clocked else None)):
        raise Unsupported("canonical interface mismatch")
    _, a = lookup(c, "inputs", "a")
    _, b = lookup(c, "inputs", "b")
    w, y = lookup(c, "outputs", "y")
    if w != width:
        raise Unsupported("canonical output width mismatch")
    latency = int(clocked)
    # No project files beyond Lean's already built library are needed to
    # recheck the generated certificate. Include the formal syntax and semantics.
    lib = Path(__file__).with_name("Canonical.lean").read_text().split("\n", 1)[1]
    step = "  rw [Netlist.stateAt]\n" if clocked else ""
    return lib + f"""
namespace Generated
open Verilog2Lean.VHDL
set_option linter.unusedSimpArgs false
def spec : Design := ⟨{json.dumps(top)}, {width-1}, {str(clocked).lower()}, {ast}⟩
def inputSource : String := {json.dumps(text)}

theorem source_exact : spec.render = inputSource ∧ spec.width = {width} ∧
    spec.latency = {latency} := by decide +kernel

theorem source_trace (s : Env) (u : Nat → Env) (t : Nat) :
    design.compiledObserve (design.compiledStateAt s u (t+{latency})) (u (t+{latency})) {width} {y} =
      spec.expr.eval (u t {width} {a}) (u t {width} {b}) := by
  rw [compiled_trace]
{step}  simp [spec, Term.eval, Op.eval, -BitVec.extractLsb'_toNat, -BitVec.toNat_xor, -BitVec.toNat_sub, -BitVec.toNat_and, -BitVec.toNat_or, {unfold(c)}]

#print axioms Verilog2Lean.VHDL.Term.lower_correct
#print axioms source_exact
#print axioms source_trace
end Generated
"""
