"""Propose an expression tree. Lean must recover the entire source exactly."""
import json
import re
from pathlib import Path

from verilog2lean.expr import Unsupported
from verilog2lean.prove import unfold, lookup


SYMBOLS = {"+": "add", "-": "sub", "xor": "bitXor", "and": "bitAnd", "or": "bitOr"}


def parse_term(rhs):
    tokens = iter(re.findall(r"[a-z]+|[^ a-z]", rhs))

    def term(depth=0):
        t = next(tokens, None)
        if t in ("a", "b"):
            return "." + t
        if t != "(" or depth >= 32:
            raise Unsupported("expected a, b or a parenthesized binary operation")
        lhs = term(depth + 1)
        op = SYMBOLS.get(next(tokens, None))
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
    feedback = len(rhs) == 2 and rhs[0] == "(others => '0')"
    if len(widths) != 2 or widths[0] != widths[1] or (not feedback and len(rhs) != 1):
        raise Unsupported("canonical source requires matching unsigned ports and canonical assignments")
    width = int(widths[0]) + 1
    clocked = "rising_edge(clk)" in text
    expected = {"a": width, "b": width}
    if clocked:
        expected["clk"] = 1
    if feedback:
        expected.update(rst=1, en=1)
        if not clocked or len(c.info["registers"]) != 1:
            raise Unsupported("expected one rising-edge feedback register")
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
    if feedback:
        code, audits = feedback_proof(text, top, c, width, rhs[1], a, b, y)
        return lib + code, audits
    ast = parse_term(rhs[0])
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
""", []


def feedback_proof(text, top, c, width, assignment, a, b, y):
    update = re.fullmatch(r"\(y (\S+) (.+)\)", assignment)
    if not update or update[1] not in SYMBOLS:
        raise Unsupported("expected (y op expression)")
    operator = SYMBOLS[update[1]]
    ast = parse_term(update[2])
    _, rst = lookup(c, "inputs", "rst")
    _, en = lookup(c, "inputs", "en")
    reg = c.info["registers"][0]
    if reg["width"] != width:
        raise Unsupported("feedback register width mismatch")
    q = reg["id"]
    audits = ["Verilog2Lean.VHDL.Feedback.lower_correct", "Verilog2Lean.VHDL.Feedback.forget_initial",
              "Generated.source_step", "Generated.source_register", "Generated.source_state",
              "Generated.source_read", "Generated.source_reset", "Generated.source_four_trace"]
    body = f"""
namespace Generated
open Verilog2Lean.VHDL
set_option linter.unusedSimpArgs false
def spec : Feedback := ⟨{json.dumps(top)}, {width-1}, .{operator}, {ast}⟩
def inputSource : String := {json.dumps(text)}

theorem source_exact : spec.render = inputSource ∧ spec.width = {width} := by decide +kernel

def pins (i : Env) : Pins {width} := ⟨i 1 {rst}, i 1 {en}, i {width} {a}, i {width} {b}⟩

theorem source_step (s i : Env) :
    design.compiledStep s i {width} {q} = spec.step (s {width} {q}) (pins i) := by
  rw [Netlist.step_correct]
  by_cases reset : i 1 {rst} = 1 <;> by_cases enabled : i 1 {en} = 1
  all_goals simp [pins, Feedback.step, spec, Term.eval, Op.eval, reset, enabled,
    -BitVec.toNat_xor, -BitVec.toNat_sub, -BitVec.toNat_and, -BitVec.toNat_or, {unfold(c)}]

theorem source_register (s i : Env) :
    design.compiledStep s i {width} {q} =
      (spec.reg {width} {rst} {en} {a} {b} {q}).lower.eval (write i {width} {q} (s {width} {q}).toNat) := by
  rw [source_step, Feedback.lower_correct]
  simp [pins, write]

theorem source_state (s : Env) (u : Nat → Env) (t : Nat) :
    design.compiledStateAt s u t {width} {q} = spec.trace (s {width} {q}) (pins ∘ u) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Netlist.compiledStateAt, source_step, ih, Feedback.trace]
    rfl

theorem source_read (s i : Env) : design.compiledObserve s i {width} {y} = s {width} {q} := by
  rw [Netlist.observe_correct]
  simp [{unfold(c)}]

theorem source_trace (s : Env) (u : Nat → Env) (t : Nat) :
    design.compiledObserve (design.compiledStateAt s u t) (u t) {width} {y} =
      spec.trace (s {width} {q}) (pins ∘ u) t := by
  rw [source_read, source_state]

theorem source_reset (s s' : Env) (u : Nat → Env) (t k : Nat) (h : u t 1 {rst} = 1) :
    design.compiledObserve (design.compiledStateAt s u (t+1+k)) (u (t+1+k)) {width} {y} =
    design.compiledObserve (design.compiledStateAt s' u (t+1+k)) (u (t+1+k)) {width} {y} := by
  rw [source_trace, source_trace]
  exact Feedback.forget_initial _ _ _ _ t h k

open Verilog2Lean.Logic in
theorem source_four_trace (s : Env) (u : Nat → Env) (t : Nat) :
    (tick design (stateAt design (liftEnv s) (liftEnv ∘ u) t) (liftEnv (u t))).2 {width} {y} =
    Word.known (spec.trace (s {width} {q}) (pins ∘ u) t) := by
  rw [(known_trace s u t).2]
  unfold liftEnv
  rw [source_trace]

#print axioms Verilog2Lean.VHDL.Term.lower_correct
#print axioms source_exact
#print axioms source_trace
end Generated
"""
    return body + "".join(f"#print axioms {n}\n" for n in audits), audits
