import Verilog2Lean.Induct

/-! # A run on which an assertion fails

A run lists values for registers in the first sample and for inputs in every
sample. A checked refutation shows that the listed values alone make the
assertion false in the last sample, while the start condition and all
assumptions of the source hold. So the run is a counterexample whatever the
values of all other wires are. -/

namespace Verilog2Lean.Witness
open Circuit Sweep Induct

/-- Width, number and value of a wire. -/
structure Row where
  width : Nat
  id : Nat
  value : Nat

/-- The value that a list gives to a number, or 0. -/
def value (rows : List Row) (i : Nat) : Nat :=
  ((rows.find? fun r => r.id == i).map Row.value).getD 0

def env (rows : List Row) : Env := fun w i => BitVec.ofNat w (value rows i)

def Row.says (f : Nat) (r : Row) : Fact := .at f (.cmp .eq (.input r.id) (.lit (BitVec.ofNat r.width r.value)))

structure Run where
  state : List Row
  /-- Inputs of each sample. The assertion fails in the last one. -/
  inputs : List (List Row)

def Run.last (r : Run) : Nat := r.inputs.length - 1
def Run.s (r : Run) : Env := env r.state
def Run.u (r : Run) (t : Nat) : Env := env (r.inputs.getD t [])

/-- No gate and no output has the number. -/
def free (n : Netlist) (i : Nat) : Bool := n.gates.all (fun b => b.id != i) && n.outputs.all fun b => b.id != i

theorem run_free (bs : List Binding) (e : Env) {w i : Nat} (h : ∀ b ∈ bs, b.id ≠ i) : run bs e w i = e w i := by
  induction bs generalizing e with
  | nil => rfl
  | cons b bs ih =>
    rw [run_cons, ih _ fun x m => h x (List.mem_cons_of_mem _ m)]
    unfold write
    rw [ite_eq_right]
    intro q; cases q; exact h b List.mem_cons_self rfl

theorem view_free {n : Netlist} {i : Nat} (h : free n i = true) (no : ∀ r ∈ n.next, r.id ≠ i) (s u : Env) (w : Nat) :
    view n s u w i = u w i := by
  simp only [free, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  rw [view, run_free _ _ h.2, run_free _ _ h.1, ports, loaded, ite_eq_right]
  rintro ⟨r, m, e⟩
  exact no r m (congrArg Prod.snd e)

/-- Registers are registers, inputs are inputs, and nothing has two values.
Open bits of the source are inputs too, with numbers among those of the gates. -/
def Run.proper (r : Run) (n : Netlist) (lo : Nat) : Bool :=
  r.state.all (fun x => n.next.any (fun b => b.id == x.id && b.width == x.width) && value r.state x.id == x.value) &&
  r.inputs.all fun rows => rows.all fun x =>
    (decide (x.id < lo) || free n x.id) && n.next.all (fun b => b.id != x.id) && value rows x.id == x.value

def Run.facts (r : Run) : List Fact :=
  r.state.map (Row.says 0) ++ (List.range r.inputs.length).flatMap fun f => (r.inputs.getD f []).map (Row.says f)

/-- What the solver has to show: start, assumptions, and the failure. -/
def aims (always start : List (Expr 1)) (goal : Expr 1) (last : Nat) : List Fact :=
  spread [0] start ++ spread (List.range (last+1)) always ++ [.at last (.inv goal)]

/-- The assertion is false for some execution that meets the start condition and all assumptions. -/
def Fails (n : Netlist) (always start : List (Expr 1)) (goal : Expr 1) (last : Nat) : Prop :=
  ∃ s u, (∀ e ∈ start, e.eval (trace n s u 0) = 1) ∧
    (∀ t, t ≤ last → ∀ e ∈ always, e.eval (trace n s u t) = 1) ∧ goal.eval (trace n s u last) = 0

theorem says_holds {k f : Nat} {v : Nat → Env} {r : Row} (h : v f r.width r.id = BitVec.ofNat r.width r.value) :
    (r.says f).Holds k v := by
  change BitVec.ofBool (v f r.width r.id == BitVec.ofNat r.width r.value) = 1
  rw [h]; simp

theorem Run.shows {r : Run} {n : Netlist} {lo top : Nat} (sh : shaped n lo top = true) (ok : r.proper n lo = true)
    (k : Nat) : ∀ q ∈ r.facts, q.Holds k (from_ n r.s r.u 0) := by
  simp only [Run.proper, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne] at ok
  intro q hq
  rcases List.mem_append.mp hq with m | m
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
    obtain ⟨⟨b, hb, e, e'⟩, same⟩ := ok.1 x hx
    apply says_holds
    have := view_register (shaped_sound sh) r.s (r.u 0) hb
    rw [e, e'] at this
    change view n r.s (r.u 0) x.width x.id = _
    rw [this, Run.s, env, same]
  · obtain ⟨f, hf, m⟩ := List.mem_flatMap.mp m
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
    have hf := List.mem_range.mp hf
    have inside : r.inputs.getD f [] ∈ r.inputs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]; exact List.getElem_mem hf
    obtain ⟨⟨low, no⟩, same⟩ := ok.2 _ inside x hx
    apply says_holds
    have : view n (n.compiledStateAt r.s r.u (0+f)) (r.u (0+f)) x.width x.id = r.u (0+f) x.width x.id := by
      rcases Bool.or_eq_true _ _ ▸ low with low | low
      · exact view_input (shaped_sound sh) _ _ (of_decide_eq_true low) no
      · exact view_free low no _ _ _
    change view n (n.compiledStateAt r.s r.u (0+f)) (r.u (0+f)) x.width x.id = _
    rw [this, Nat.zero_add, Run.u, env, same]

/-- A checked run is a counterexample. -/
theorem Run.fails {r : Run} {n : Netlist} {lo top : Nat} {p : Proof} {always start : List (Expr 1)} {goal : Expr 1}
    (sh : shaped n lo top = true) (ok : r.proper n lo = true)
    (given : check n p r.facts (aims always start goal r.last) = true) : Fails n always start goal r.last := by
  have h := check_sound sh given r.s r.u 0 (r.shows sh ok _)
  refine ⟨r.s, r.u, ?_, ?_, ?_⟩
  · intro e he
    exact spread_holds.mp (fun q m => h q (List.mem_append_left _ (List.mem_append_left _ m))) 0 (List.mem_singleton.mpr rfl) e he
  · intro t ht e he
    have := spread_holds.mp (fun q m => h q (List.mem_append_left _ (List.mem_append_right _ m))) t
      (List.mem_range.mpr (by omega)) e he
    rwa [from_, Nat.zero_add] at this
  · have := h (.at r.last (.inv goal)) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    change ~~~(goal.eval (from_ n r.s r.u 0 r.last)) = 1 at this
    rw [from_, Nat.zero_add] at this
    have key : ∀ x : BitVec 1, ~~~x = 1 → x = 0 := by decide
    exact key _ this

end Verilog2Lean.Witness
