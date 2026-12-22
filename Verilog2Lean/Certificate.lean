import Verilog2Lean.Validate
import Verilog2Lean.Trie

/-! A reducible certificate checker for the original width and wiring contract. -/
namespace Verilog2Lean.Circuit.Certificate

def expr (e : Expr w) (t : Trie Nat) : Bool :=
  match e with
  | .input i => decide (0 < w) && Trie.get t i == some w
  | .lit _ => decide (0 < w)
  | .inv x => expr x t
  | .bin _ x y => expr x t && expr y t
  | .mux s a b => expr s t && expr a t && expr b t
  | .cat a b => expr a t && expr b t
  | @Expr.slice m _ i x => decide (0 < w) && decide (i+w ≤ m) && expr x t
  | .cmp _ a b => expr a t && expr b t
  | .zext x => decide (0 < w) && expr x t
  | .sext x => decide (0 < w) && expr x t

def declare (t : Trie Nat) (p : Nat × Nat) : Option (Trie Nat) :=
  if p.1 = 0 ∨ (Trie.get t p.2).isSome then none else some (Trie.put t p.2 p.1)

def gate (t : Trie Nat) (b : Binding) : Option (Trie Nat) :=
  if expr b.rhs t then declare t b.port else none

def check (n : Netlist) (inputs : List (Nat × Nat)) : Option (Trie Nat) := do
  let i ← inputs.foldlM declare Trie.empty
  let r ← (n.next.map Binding.port).foldlM declare i
  let g ← n.gates.foldlM gate r
  if n.next.all (fun b => expr b.rhs g) && n.outputs.all (fun b => expr b.rhs g) then
    (n.outputs.map Binding.port).foldlM declare g
  else none

def Same (t : Trie Nat) (d : Scope) : Prop := ∀ i, Trie.get t i = d[i]?

theorem read_eq (e : Expr w) {t : Trie Nat} {d : Scope} (h : Same t d) :
    expr e t = e.valid d := by
  induction e <;> simp_all only [expr, Expr.valid, Same]

theorem declare_eq {t : Trie Nat} {d : Scope} (h : Same t d) (p : Nat × Nat) :
    Option.Rel Same (declare t p) (extend d p) := by
  unfold declare extend
  rw [h,Std.HashMap.contains_eq_isSome_getElem?]
  split
  · constructor
  · constructor
    intro i
    simp only [Trie.get_put,Std.HashMap.getElem?_insert,h i,beq_iff_eq]

theorem gate_eq {t : Trie Nat} {d : Scope} (h : Same t d) (b : Binding) :
    Option.Rel Same (gate t b) (checkGate d b) := by
  unfold gate checkGate
  rw [read_eq _ h]
  split
  · exact declare_eq h _
  · constructor

private theorem chain {a : Option (Trie Nat)} {b : Option Scope} (h : Option.Rel Same a b)
    {f : Trie Nat → Option (Trie Nat)} {g : Scope → Option Scope}
    (step : ∀ t d, Same t d → Option.Rel Same (f t) (g d)) :
    Option.Rel Same (a.bind f) (b.bind g) := by
  cases h with
  | none => constructor
  | some e => exact step _ _ e

private theorem fold {α : Type} (xs : List α) {f : Trie Nat → α → Option (Trie Nat)}
    {g : Scope → α → Option Scope}
    (step : ∀ {t d}, Same t d → ∀ x, Option.Rel Same (f t x) (g d x))
    {t : Trie Nat} {d : Scope} (h : Same t d) :
    Option.Rel Same (xs.foldlM f t) (xs.foldlM g d) := by
  induction xs generalizing t d with
  | nil => exact .some h
  | cons x xs ih =>
    simp only [List.foldlM_cons,bind]
    exact chain (step h x) (fun _ _ rel => ih rel)

theorem equivalent (n : Netlist) (inputs : List (Nat × Nat)) :
    (check n inputs).isSome = n.valid inputs := by
  have result : Option.Rel Same (check n inputs) (n.validate inputs) := by
    simp only [check,Netlist.validate,declareAll,checkGates,bind]
    have emp : Same Trie.empty ∅ := by intro i; simp [Trie.get_empty]
    apply chain (fold inputs declare_eq emp)
    intro _ _ i
    apply chain (fold _ declare_eq i)
    intro _ _ r
    apply chain (fold _ gate_eq r)
    intro t d g
    have all (xs : List Binding) :
        xs.all (fun b => expr b.rhs t) = xs.all (fun b => b.rhs.valid d) :=
      List.all_congr rfl (fun b => read_eq _ g)
    rw [all,all]
    split
    · exact fold _ declare_eq g
    · constructor
  unfold Netlist.valid
  generalize check n inputs = a at *
  generalize n.validate inputs = b at *
  cases result <;> rfl

end Verilog2Lean.Circuit.Certificate
