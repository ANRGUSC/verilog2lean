import Verilog2Lean.Netlist

/-! Operational cell semantics and checked lowering of register priority. -/
namespace Verilog2Lean.Circuit

structure Control where
  wire : Expr 1
  high : Bool

def Control.active (c : Control) (env : Env) : Prop :=
  c.wire.eval env = BitVec.ofBool c.high

instance (c : Control) (env : Env) : Decidable (c.active env) :=
  inferInstanceAs (Decidable (c.wire.eval env = BitVec.ofBool c.high))

def Control.select (c : Control) : Expr 1 := if c.high then c.wire else .inv c.wire

theorem Control.correct (c : Control) (env : Env) :
    c.select.eval env = 1 ↔ c.active env := by
  have flip : ∀ x : BitVec 1, ~~~x = 1 ↔ x = 0 := by decide +kernel
  cases c with
  | mk wire high => cases high <;> simp [select, active, Expr.eval] <;> exact flip _

inductive Kind where
  | dff | dffe | sdff | sdffe | sdffce | adff | adffe

structure Register where
  width : Nat
  id : Nat
  kind : Kind
  data : Expr width
  enable : Control
  reset : Control
  value : Expr width
  edge : Option Nat

namespace Register

def fires (r : Register) (env : Env) : Prop :=
  match r.edge with
  | none => True
  | some i => env 1 i = 1

instance (r : Register) (env : Env) : Decidable (r.fires env) := by
  unfold fires
  split <;> infer_instance

/-- A sample updates the old value from the input pins. Both forms of
synchronous enable/reset ordering and both asynchronous forms are explicit. -/
def sample (r : Register) (env : Env) : BitVec r.width :=
  let q := env r.width r.id
  let d := r.data.eval env
  let v := r.value.eval env
  match r.kind with
  | .dff => if r.fires env then d else q
  | .dffe => if r.fires env ∧ r.enable.active env then d else q
  | .sdff => if r.fires env then (if r.reset.active env then v else d) else q
  | .sdffe =>
    if r.fires env ∧ r.reset.active env then v
    else if r.fires env ∧ r.enable.active env then d else q
  | .sdffce =>
    if r.fires env ∧ r.enable.active env then (if r.reset.active env then v else d) else q
  | .adff => if r.reset.active env then v else if r.fires env then d else q
  | .adffe =>
    if r.reset.active env then v else if r.fires env ∧ r.enable.active env then d else q

/-- Construct a synchronous DAG expression. All RHS pins refer to a single
settled pre-update environment, even on simultaneous edge events. -/
def lower (r : Register) : Expr r.width :=
  let q := Expr.input r.id
  let en := fun d => Expr.mux r.enable.select d q
  let rst := fun d => Expr.mux r.reset.select r.value d
  let tick := fun d => match r.edge with
    | none => d
    | some i => Expr.mux (.input i) d q
  match r.kind with
  | .dff => tick r.data
  | .dffe => tick (en r.data)
  | .sdff => tick (rst r.data)
  | .sdffe => tick (rst (en r.data))
  | .sdffce => tick (en (rst r.data))
  | .adff => rst (tick r.data)
  | .adffe => rst (tick (en r.data))

theorem lower_correct (r : Register) (env : Env) : r.lower.eval env = r.sample env := by
  cases h : r.kind <;> cases e : r.edge <;>
    simp only [lower, sample, h, e, fires, Expr.eval, Control.correct, ite_true, true_and] <;>
    grind

def binding (r : Register) : Binding := ⟨r.width, r.id, r.lower⟩

def port (r : Register) : Port :=
  ⟨r.width, r.id, fun env => (r.sample env).toNat⟩

theorem ports (rs : List Register) :
    (rs.map binding).map Binding.source = rs.map port := by
  simp [List.map_map, Function.comp_def, binding, Binding.source, lower_correct, port]

end Register

/-- The only equality to discharge per generated netlist is structural equality
of the emitted register bank to the independent decoder's lowering. -/
theorem Netlist.registers_correct (n : Netlist) (rs : List Register)
    (ok : n.next = rs.map Register.binding) (s u : Env) :
    n.compiledStep s u =
      install (rs.map Register.port) zeros
        (fun _ p => p.read (n.source.wires install s u)) := by
  rw [step_correct]
  change install (n.next.map Binding.source) zeros
    (fun _ p => p.read (n.source.wires install s u)) = _
  rw [ok, Register.ports]

end Verilog2Lean.Circuit
