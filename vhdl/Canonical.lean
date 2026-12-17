import Verilog2Lean.Compiler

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

end Verilog2Lean.VHDL
