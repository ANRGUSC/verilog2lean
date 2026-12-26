import Verilog2Lean.Elastic
import Verilog2Lean.Witness

/-! # A block inside a larger circuit

The translation of a design with instances is one flat circuit. This file shows that a run of the
flat circuit contains a run of each instance, as the circuit of its module alone would do it, with
the same wires at the interfaces. Together with `Comp.seq_from` this makes the flat circuit a
refinement of the composition of its blocks, so that the contract of the composition holds for it.

`joint` adds a copy of the gates of each block to the flat circuit. The copy reads the
registers of the flat circuit and the nets at the ports of the instance (`Seat`). A solver then
proves for one cycle that the next values of those registers and the output nets are the ones that
the block computes (`Seat.facts`). The rest is induction over time, done here once and for all. -/

namespace Verilog2Lean.Compose
open Circuit Induct Queue
open Sweep (run run_cons eval_reads eval_under run_frame ordered under results loaded step_eq)

/-- What stands in the flat circuit for each port, register and output of a block. The gates of its
copy have the numbers of the block plus an offset. -/
structure Seat where
  pins : List Binding
  offset : Nat

def Seat.wiring (q : Seat) : Wiring := fun w i =>
  match q.pins.find? fun b => b.id == i with
  | some b => if h : b.width = w then h ▸ b.rhs else .lit 0
  | none => .input (i + q.offset)

/-- The copy of the gates. -/
def Seat.gates (q : Seat) (n : Netlist) : List Binding :=
  n.gates.map fun g => ⟨g.width, g.id + q.offset, g.rhs.plug q.wiring⟩

/-- In a window of two samples: registers take the next values of the block, and nets show its outputs. -/
def Seat.facts (q : Seat) (n : Netlist) : List Fact :=
  n.next.map (fun r => .over (.cmp .eq (place 1 (q.wiring r.width r.id)) (place 0 (r.rhs.plug q.wiring)))) ++
  n.outputs.map fun o => .at 0 (.cmp .eq (q.wiring o.width o.id) (o.rhs.plug q.wiring))

/-- No gate of the block has the number of a port. -/
def Seat.free (q : Seat) (n : Netlist) : Bool := n.gates.all fun g => q.pins.all fun b => b.id != g.id

theorem Seat.wiring_gate {q : Seat} {n : Netlist} (h : q.free n = true) {g : Binding} (m : g ∈ n.gates) :
    q.wiring g.width g.id = .input (g.id + q.offset) := by
  have none_ : (q.pins.find? fun b => b.id == g.id) = none := by
    rw [List.find?_eq_none]
    intro b hb
    have := List.all_eq_true.mp (List.all_eq_true.mp h g m) b hb
    simpa using this
  rw [Seat.wiring, none_]

/-- Writing values that are there already changes nothing. -/
theorem run_same {bs : List Binding} {e : Env} (h : ∀ b ∈ bs, b.rhs.eval e = e b.width b.id) : run bs e = e := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have one : write e b.width b.id (b.rhs.eval e).toNat = e := by
      funext w i
      unfold write
      split
      · rename_i eq; cases eq; rw [h b List.mem_cons_self]; simp
      · rfl
    rw [run_cons, one]
    exact ih fun x m => h x (List.mem_cons_of_mem _ m)

/-- A run of the large circuit, seen through the ports and registers of the instance, is a run of the block. -/
theorem Seat.runs {q : Seat} {n m : Netlist} {lo top lo' top' : Nat} (shn : shaped n lo top = true) (shm : shaped m lo' top' = true)
    (free : q.free n = true) (inside : ∀ g ∈ q.gates n, g ∈ m.gates)
    (facts : ∀ s u t, ∀ f ∈ q.facts n, f.Holds 2 (from_ m s u t)) (s : Env) (u : Nat → Env) :
    trace n (connect q.wiring (trace m s u 0)) (fun t => connect q.wiring (trace m s u t)) =
      fun t => connect q.wiring (trace m s u t) := by
  have one : ∀ t S, (∀ r ∈ n.next, S r.width r.id = connect q.wiring (trace m s u t) r.width r.id) →
      view n S (connect q.wiring (trace m s u t)) = connect q.wiring (trace m s u t) := by
    intro t S hS
    have start : ports n S (connect q.wiring (trace m s u t)) = connect q.wiring (trace m s u t) := by
      funext w i
      rw [ports, loaded]
      split
      · rename_i h; obtain ⟨r, mr, e⟩ := h; cases e; exact hS r mr
      · rfl
    rw [view, start, run_same (bs := n.gates), run_same]
    · intro o mo
      have := facts s u t _ (List.mem_append_right _ (List.mem_map_of_mem mo))
      have := eq_eval.mp (show (Expr.cmp .eq _ _).eval (from_ m s u t 0) = 1 from this)
      rw [← eval_plug]; exact this.symm
    · intro g mg
      rw [← eval_plug, connect, Seat.wiring_gate free mg]
      exact (view_gate (shaped_sound shm) _ _ (inside _ (List.mem_map_of_mem mg))).symm
  have state : ∀ t, ∀ r ∈ n.next, n.compiledStateAt (connect q.wiring (trace m s u 0))
      (fun t => connect q.wiring (trace m s u t)) t r.width r.id = connect q.wiring (trace m s u t) r.width r.id := by
    intro t
    induction t with
    | zero => exact fun _ _ => rfl
    | succ t ih =>
      intro r mr
      have := view_next (shaped_sound shn) (n.compiledStateAt (connect q.wiring (trace m s u 0)) (fun t => connect q.wiring (trace m s u t)) t)
        (connect q.wiring (trace m s u t)) mr (connect q.wiring (trace m s u t))
      rw [view_register (shaped_sound shn) _ _ mr, one t _ ih] at this
      refine this.trans ?_
      have f := facts s u t _ (List.mem_append_left _ (List.mem_map_of_mem mr))
      have f := eq_eval.mp (show (Expr.cmp .eq _ _).eval (window 2 (from_ m s u t)) = 1 from f)
      rw [place_eval (by decide), place_eval (by decide), eval_plug] at f
      exact f.symm
  funext t
  exact one t _ (state t)

/-! ## The flat circuit with copies -/

/-- The flat circuit with more gates and without outputs. -/
def joint (n : Netlist) (extra : List Binding) : Netlist := ⟨n.gates ++ extra, n.next, []⟩

theorem results_congr {rows : List Binding} {a b : Env} (h : ∀ r ∈ rows, r.rhs.eval a = r.rhs.eval b) :
    results rows a = results rows b := by
  unfold results install
  generalize zeros = z
  induction rows generalizing z with
  | nil => rfl
  | cons r l ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    change List.foldl _ (write z r.width r.id (r.rhs.eval a).toNat) _ = List.foldl _ (write z r.width r.id (r.rhs.eval b).toNat) _
    rw [h r List.mem_cons_self]
    exact ih (fun q m => h q (List.mem_cons_of_mem _ m)) _

section Joint
variable {n : Netlist} {lo top : Nat} {extra : List Binding}

theorem joint_run (high : extra.all (fun b => decide (top ≤ b.id)) = true) (e : Env) {w i : Nat} (h : i < top) :
    run (n.gates ++ extra) e w i = run n.gates e w i := by
  rw [run_append, Witness.run_free]
  intro b hb eq
  have := of_decide_eq_true (List.all_eq_true.mp high b hb)
  omega

/-- The additional gates do not disturb the registers. -/
theorem joint_state (sh : shaped n lo top = true) (high : extra.all (fun b => decide (top ≤ b.id)) = true) (s : Env) (u : Nat → Env) (t : Nat) :
    (joint n extra).compiledStateAt s u t = n.compiledStateAt s u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Netlist.compiledStateAt, Netlist.compiledStateAt, ih, Netlist.step_correct, Netlist.step_correct, step_eq, step_eq]
    refine results_congr fun r m => eval_under _ ((shaped_sound sh).registers r m).2 fun w i h => ?_
    exact joint_run high _ h

/-- Wires other than outputs have the same values in both circuits. -/
theorem joint_low (sh : shaped n lo top = true) (high : extra.all (fun b => decide (top ≤ b.id)) = true) (s : Env) (u : Nat → Env) (t : Nat)
    {w i : Nat} (h : i < top) : trace n s u t w i = trace (joint n extra) s u t w i := by
  rw [trace, trace, joint_state sh high, view, view, run_frame _ (shaped_sound sh).outputs _ _ _ h]
  exact (joint_run high _ h).symm

/-- Outputs show their expressions. -/
theorem joint_output (sh : shaped n lo top = true) (high : extra.all (fun b => decide (top ≤ b.id)) = true) (s : Env) (u : Nat → Env) (t : Nat)
    {o : Binding} (m : o ∈ n.outputs) (low : under top o.rhs = true) :
    trace n s u t o.width o.id = o.rhs.eval (trace (joint n extra) s u t) := by
  rw [trace, view_output (shaped_sound sh) _ _ m]
  exact eval_under _ low fun w i h => joint_low sh high s u t h

end Joint

/-! ## Nets between the instances -/

/-- The wires of a stream inside the flat circuit. -/
structure Net (w : Nat) where
  valid : Expr 1
  data : Expr w
  ready : Expr 1

def Net.chan {w : Nat} (c : Net w) (v : Nat → Env) : Chan (BitVec w) :=
  ⟨fun t => (c.valid.eval (v t) == 1, c.data.eval (v t)), fun t => c.ready.eval (v t) == 1⟩

/-- The reset net, read in each sample. -/
def level (e : Expr 1) (high : Bool) (v : Nat → Env) (t : Nat) : Bool := (e.eval (v t) == 1) == high

/-- The instance has this net at its port. -/
def Seat.meets (q : Seat) (p : Ports) {w : Nat} (c : Net w) : Prop :=
  q.wiring 1 p.valid = c.valid ∧ q.wiring w p.data = c.data ∧ q.wiring 1 p.ready = c.ready

theorem Seat.chan_eq {q : Seat} {p : Ports} {w : Nat} {c : Net w} (h : q.meets p c) (v : Nat → Env) :
    (p.plug w).wires (fun t => connect q.wiring (v t)) = c.chan v := by
  obtain ⟨a, b, d⟩ := h
  rw [Net.chan, ← a, ← b, ← d]; rfl

variable {w w₁ w₂ v : Nat}

/-- An instance with one stream in and one out runs as the component of its module. -/
theorem Seat.stage {q : Seat} {n : Netlist} {lo top reset : Nat} {high : Bool} {x y : Ports} {a : Net w} {b : Net v} {r : Expr 1}
    (sh : shaped n lo top = true) (ok : (stageBlock n w v reset high x y).proper lo = true) {S : Env} {V : Nat → Env}
    (runs : trace n S (fun t => connect q.wiring (V t)) = fun t => connect q.wiring (V t))
    (hr : q.wiring 1 reset = r) (hx : q.meets x a) (hy : q.meets y b) :
    (stageBlock n w v reset high x y).comp.From S (level r high V) (a.chan V) (b.chan V) := by
  have h := Block.behaves sh ok S (fun t => connect q.wiring (V t))
  change (stageBlock n w v reset high x y).comp.From S (resets reset high (trace n S _)) ((x.plug w).wires (trace n S _)) ((y.plug v).wires (trace n S _)) at h
  rw [runs, Seat.chan_eq hx, Seat.chan_eq hy] at h
  subst hr
  exact h

/-- The same for an instance that merges two streams. -/
theorem Seat.join {q : Seat} {n : Netlist} {lo top reset : Nat} {high : Bool} {x y z : Ports} {a : Net w₁} {b : Net w₂} {c : Net v} {r : Expr 1}
    {hf hb} (sh : shaped n lo top = true) (ok : (joinBlock n w₁ w₂ v reset high x y z hf hb).proper lo = true) {S : Env} {V : Nat → Env}
    (runs : trace n S (fun t => connect q.wiring (V t)) = fun t => connect q.wiring (V t))
    (hr : q.wiring 1 reset = r) (hx : q.meets x a) (hy : q.meets y b) (hz : q.meets z c) :
    (joinBlock n w₁ w₂ v reset high x y z hf hb).comp.From S (level r high V) ((a.chan V).pair (b.chan V)) (c.chan V) := by
  have h := Block.behaves sh ok S (fun t => connect q.wiring (V t))
  change (joinBlock n w₁ w₂ v reset high x y z hf hb).comp.From S (resets reset high (trace n S _))
    (((x.plug w₁).wires (trace n S _)).pair ((y.plug w₂).wires (trace n S _))) ((z.plug v).wires (trace n S _)) at h
  rw [runs, Seat.chan_eq hx, Seat.chan_eq hy, Seat.chan_eq hz] at h
  subst hr
  exact h

/-- A port of the flat circuit shows this net. -/
def Shows (n : Netlist) (extra : List Binding) (p : Ports) (c : Net w) : Prop := ∀ s u t,
  trace n s u t 1 p.valid = c.valid.eval (trace (joint n extra) s u t) ∧
  trace n s u t w p.data = c.data.eval (trace (joint n extra) s u t) ∧
  trace n s u t 1 p.ready = c.ready.eval (trace (joint n extra) s u t)

theorem Shows.chan {n : Netlist} {extra : List Binding} {p : Ports} {c : Net w} (h : Shows n extra p c) (s : Env) (u : Nat → Env) :
    (p.plug w).wires (trace n s u) = c.chan (trace (joint n extra) s u) := by
  have a := fun t => (h s u t).1
  have b := fun t => (h s u t).2.1
  have d := fun t => (h s u t).2.2
  simp only [Net.chan, ← a, ← b, ← d]; rfl

theorem level_eq {n : Netlist} {extra : List Binding} {lo top reset : Nat} {high : Bool} (sh : shaped n lo top = true)
    (up : extra.all (fun b => decide (top ≤ b.id)) = true) (h : reset < top) (s : Env) (u : Nat → Env) :
    resets reset high (trace n s u) = level (.input reset) high (trace (joint n extra) s u) := by
  funext t
  rw [resets, level, joint_low sh up s u t h]; rfl

/-- An input stream of the flat circuit, whose ready output has the expression of the net. -/
theorem shows_in {n : Netlist} {extra : List Binding} {lo top : Nat} {p : Ports} {r : Expr 1} (sh : shaped n lo top = true)
    (up : extra.all (fun b => decide (top ≤ b.id)) = true) (hv : p.valid < top) (hd : p.data < top)
    (hr : (⟨1, p.ready, r⟩ : Binding) ∈ n.outputs) (low : under top r = true) :
    Shows n extra p (⟨.input p.valid, .input p.data, r⟩ : Net w) :=
  fun s u t => ⟨joint_low sh up s u t hv, joint_low sh up s u t hd, joint_output sh up s u t hr low⟩

/-- An output stream of the flat circuit. -/
theorem shows_out {n : Netlist} {extra : List Binding} {lo top : Nat} {p : Ports} {a : Expr 1} {d : Expr w} (sh : shaped n lo top = true)
    (up : extra.all (fun b => decide (top ≤ b.id)) = true) (hr : p.ready < top)
    (hv : (⟨1, p.valid, a⟩ : Binding) ∈ n.outputs) (hd : (⟨w, p.data, d⟩ : Binding) ∈ n.outputs)
    (la : under top a = true) (ld : under top d = true) : Shows n extra p (⟨a, d, .input p.ready⟩ : Net w) :=
  fun s u t => ⟨joint_output sh up s u t hv la, joint_output sh up s u t hd ld, joint_low sh up s u t hr⟩

/-- A circuit with one stream in and one out refines a component if each of its runs is one of that. -/
theorem refines_stage {n : Netlist} {lo top reset : Nat} {high : Bool} {x y : Ports}
    (sh : shaped n lo top = true) (ok : (stageBlock n w v reset high x y).proper lo = true)
    {d : Comp Bool (Stream (BitVec w)) (Stream (BitVec v))}
    (h : ∀ s u, d.Behaves (resets reset high (trace n s u)) ((x.plug w).wires (trace n s u)) ((y.plug v).wires (trace n s u))) :
    (stageBlock n w v reset high x y).comp.Refines d := by
  rintro g a b ⟨s, r⟩
  obtain ⟨u, rfl, rfl, rfl⟩ := Block.shown sh ok r
  exact h s u

theorem refines_join {n : Netlist} {lo top reset : Nat} {high : Bool} {x y z : Ports} {hf hb}
    (sh : shaped n lo top = true) (ok : (joinBlock n w₁ w₂ v reset high x y z hf hb).proper lo = true)
    {d : Comp Bool (Stream (BitVec w₁) ⊗ Stream (BitVec w₂)) (Stream (BitVec v))}
    (h : ∀ s u, d.Behaves (resets reset high (trace n s u)) (((x.plug w₁).wires (trace n s u)).pair ((y.plug w₂).wires (trace n s u)))
      ((z.plug v).wires (trace n s u))) :
    (joinBlock n w₁ w₂ v reset high x y z hf hb).comp.Refines d := by
  rintro g a b ⟨s, r⟩
  obtain ⟨u, rfl, rfl, rfl⟩ := Block.shown sh ok r
  exact h s u

end Verilog2Lean.Compose
