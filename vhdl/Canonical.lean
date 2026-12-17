import Verilog2Lean.Register

/-!
Two-state unsigned VHDL expressions on ports a and b.
A concrete translation certificate checks both the literal source rendering
and the generated output at every sample. The printer deliberately fixes
whitespace, names and operator precedence for this restricted source language.
-/
namespace Verilog2Lean.VHDL
open Verilog2Lean.Circuit

inductive Op where
  | add | sub | bitAnd | bitOr | bitXor

def Op.render : Op → String
  | .add => "+"
  | .sub => "-"
  | .bitAnd => "and"
  | .bitOr => "or"
  | .bitXor => "xor"

def Op.eval (op : Op) (x y : BitVec w) : BitVec w :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .bitAnd => x &&& y
  | .bitOr => x ||| y
  | .bitXor => x ^^^ y

def Op.lower : Op → Binary
  | .add => .add
  | .sub => .sub
  | .bitAnd => .and
  | .bitOr => .or
  | .bitXor => .xor

inductive Term where
  | a | b
  | bin (op : Op) (lhs rhs : Term)

def Term.render : Term → String
  | .a => "a"
  | .b => "b"
  | .bin op x y => "(" ++ x.render ++ " " ++ op.render ++ " " ++ y.render ++ ")"

def Term.eval (t : Term) (a b : BitVec w) : BitVec w :=
  match t with
  | .a => a
  | .b => b
  | .bin op x y => op.eval (x.eval a b) (y.eval a b)

def Term.lower (t : Term) (a b : Expr w) : Expr w :=
  match t with
  | .a => a
  | .b => b
  | .bin op x y => .bin op.lower (x.lower a b) (y.lower a b)

/-- Direct lowering preserves the two-state denotation at any word width.
The external synthesis path is separately validated per design. -/
theorem Term.lower_correct (t : Term) (a b : Expr w) (e : Env) :
    (t.lower a b).eval e = t.eval (a.eval e) (b.eval e) := by
  induction t with
  | a | b => rfl
  | bin op x y ihx ihy =>
    rw [Term.lower, Expr.eval, Term.eval, ihx, ihy]
    cases op <;> rfl

structure Design where
  name : String
  high : Nat
  clocked : Bool
  expr : Term

def Design.width (d : Design) := d.high + 1

def Design.latency (d : Design) : Nat := if d.clocked then 1 else 0

def Design.render (d : Design) : String :=
  let ty := "unsigned(" ++ toString d.high ++ " downto 0)"
  let clk := if d.clocked then "clk : in std_logic;\n        " else ""
  let assignment := "y <= " ++ d.expr.render ++ ";\n"
  let body := if d.clocked then
      "  process(clk)\n  begin\n    if rising_edge(clk) then\n      " ++ assignment ++
      "    end if;\n  end process;\n"
    else "  " ++ assignment
  "library ieee;\nuse ieee.std_logic_1164.all;\nuse ieee.numeric_std.all;\n" ++
  "entity " ++ d.name ++ " is\n  port (" ++ clk ++ "a, b : in " ++ ty ++ ";\n" ++
  "        y : out " ++ ty ++ ");\nend entity;\n" ++
  "architecture rtl of " ++ d.name ++ " is\nbegin\n" ++ body ++ "end architecture;\n"

/-- One rising edge, synchronous clear, enable, and a feedback update
`y <= (y op expr)`. The output port is readable in VHDL-2008. -/
structure Feedback where
  name : String
  high : Nat
  op : Op
  expr : Term

structure Pins (w : Nat) where
  rst : BitVec 1
  en : BitVec 1
  a : BitVec w
  b : BitVec w

namespace Feedback

def width (d : Feedback) := d.high + 1

def render (d : Feedback) : String :=
  let ty := "unsigned(" ++ toString d.high ++ " downto 0)"
  "library ieee;\nuse ieee.std_logic_1164.all;\nuse ieee.numeric_std.all;\n" ++
  "entity " ++ d.name ++ " is\n  port (clk, rst, en : in std_logic;\n" ++
  "        a, b : in " ++ ty ++ ";\n        y : out " ++ ty ++ ");\nend entity;\n" ++
  "architecture rtl of " ++ d.name ++ " is\nbegin\n  process(clk)\n  begin\n" ++
  "    if rising_edge(clk) then\n      if rst = '1' then\n" ++
  "        y <= (others => '0');\n      elsif en = '1' then\n" ++
  "        y <= (y " ++ d.op.render ++ " " ++ d.expr.render ++ ");\n" ++
  "      end if;\n    end if;\n  end process;\nend architecture;\n"

/-- The old output is read before the new value is assigned. -/
def step (d : Feedback) (y : BitVec w) (p : Pins w) : BitVec w :=
  if p.rst = 1 then 0 else if p.en = 1 then d.op.eval y (d.expr.eval p.a p.b) else y

def trace (d : Feedback) (initial : BitVec w) (u : Nat → Pins w) : Nat → BitVec w
  | 0 => initial
  | t+1 => d.step (d.trace initial u t) (u t)

/-- Lower the update to the typed register language, independently of synthesis. -/
def reg (d : Feedback) (w rst en a b y : Nat) : Register :=
  ⟨w, y, .sdffe, .bin d.op.lower (.input y) (d.expr.lower (.input a) (.input b)),
   ⟨.input en, true⟩, ⟨.input rst, true⟩, .lit 0, none⟩

theorem lower_correct (d : Feedback) (w rst en a b y : Nat) (e : Env) :
    (d.reg w rst en a b y).lower.eval e =
      d.step (e w y) ⟨e 1 rst, e 1 en, e w a, e w b⟩ := by
  rw [Register.lower_correct]
  simp [reg, Register.sample, Register.fires, Control.active, Expr.eval,
    Term.lower_correct, BitVec.ofBool, step]
  cases d.op <;> rfl

/-- A reset at any time erases the old register value for all future samples. -/
theorem forget_initial (d : Feedback) (x y : BitVec w) (u : Nat → Pins w)
    (t : Nat) (h : (u t).rst = 1) (k : Nat) :
    d.trace x u (t+1+k) = d.trace y u (t+1+k) := by
  induction k with
  | zero => simp [trace, step, h]
  | succ k ih => rw [Nat.add_succ, trace, trace, ih]

end Feedback
end Verilog2Lean.VHDL
