import Verilog2Lean.Compiler

/-!
A single synchronous domain. Gate bindings read earlier bindings in order.
All register updates and output samples read the same pre-edge gate values.
The source interpreter uses functional update. Translation compiles each
expression to code and indexes the values by (width, port number).
-/
namespace Verilog2Lean.Circuit

structure Binding where
  width : Nat
  id : Nat
  rhs : Expr width

structure Netlist where
  gates : List Binding
  next : List Binding
  outputs : List Binding

/-- Only declared register or output IDs carry results in the respective bank. -/
def zeros : Env := fun _ _ => 0

def write (base : Env) (w id v : Nat) : Env :=
  fun m i => if (w, id) = (m, i) then BitVec.ofNat m v else base m i

/-- A port with a precomputed evaluator. -/
structure Port where
  width : Nat
  id : Nat
  read : Env → Nat

def Binding.source (b : Binding) : Port :=
  ⟨b.width, b.id, fun env => (b.rhs.eval env).toNat⟩

/-- Capture the instruction sequence once, outside the evaluator closure. -/
def Binding.target (b : Binding) : Port :=
  let code := compile b.rhs
  ⟨b.width, b.id, fun env =>
    ((evalCode b.width env code).get (by simp [code, checked])).toNat⟩

theorem Binding.target_correct (b : Binding) : b.target = b.source := by
  simp [target, source, checked]

abbrev Loader := List Port → Env → (Env → Port → Nat) → Env

/-- Reference evaluation using a chain of functional updates. -/
def install (ps : List Port) (base : Env) (value : Env → Port → Nat) : Env :=
  ps.foldl (fun acc p => write acc p.width p.id (value acc p)) base

abbrev Cache := Std.HashMap (Nat × Nat) Nat

def overlay (base : Env) (table : Cache) : Env := fun w id =>
  match table[(w, id)]? with
  | none => base w id
  | some v => BitVec.ofNat w v

theorem overlay_insert (base : Env) (table : Cache) (w i v : Nat) :
    overlay base (table.insert (w,i) v) = write (overlay base table) w i v := by
  funext m j
  simp only [overlay, write, Std.HashMap.getElem?_insert, beq_iff_eq]
  by_cases h : (w, i) = (m, j) <;> simp only [h, ite_true, ite_false]

def fill (ps : List Port) (base : Env) (value : Env → Port → Nat) (table : Cache) : Cache :=
  ps.foldl (fun acc p => acc.insert (p.width, p.id) (value (overlay base acc) p)) table

theorem fill_correct (ps : List Port) (base : Env) (value : Env → Port → Nat) (table : Cache) :
    overlay base (fill ps base value table) = install ps (overlay base table) value := by
  induction ps generalizing table with
  | nil => rfl
  | cons p ps ih =>
    simp only [fill, install, List.foldl_cons] at ih ⊢
    rw [ih, overlay_insert]

/-- Evaluate each occurrence once, including a shared subexpression at a
numbered gate. The hash map deals with sparse IDs. -/
def indexed (ps : List Port) (base : Env) (value : Env → Port → Nat) : Env :=
  overlay base (fill ps base value ∅)

theorem indexed_correct : indexed = install := by
  funext ps base value
  rw [indexed, fill_correct]
  have empty : overlay base ∅ = base := by funext w i; simp [overlay]
  rw [empty]

structure Program where
  gates : List Port
  next : List Port
  outputs : List Port

def Netlist.source (n : Netlist) : Program :=
  ⟨n.gates.map Binding.source, n.next.map Binding.source, n.outputs.map Binding.source⟩

def Netlist.program (n : Netlist) : Program :=
  ⟨n.gates.map Binding.target, n.next.map Binding.target, n.outputs.map Binding.target⟩

theorem Netlist.program_correct (n : Netlist) : n.program = n.source := by
  have h : Binding.target = Binding.source := funext Binding.target_correct
  rw [program, source, h]

def Program.wires (p : Program) (load : Loader) (state inputs : Env) : Env :=
  let start := load p.next inputs (fun _ r => (state r.width r.id).toNat)
  load p.gates start (fun env g => g.read env)

/-- First component is the state after the edge. Second component is
the combinational output before the edge, including any input bypass. -/
def Program.tick (p : Program) (load : Loader) (state inputs : Env) : Env × Env :=
  let env := p.wires load state inputs
  (load p.next zeros (fun _ r => r.read env),
   load p.outputs zeros (fun _ o => o.read env))

namespace Netlist

def step (n : Netlist) (state inputs : Env) : Env :=
  (n.source.tick install state inputs).1

def observe (n : Netlist) (state inputs : Env) : Env :=
  (n.source.tick install state inputs).2

def compiledStep (n : Netlist) (state inputs : Env) : Env :=
  (n.program.tick indexed state inputs).1

def compiledObserve (n : Netlist) (state inputs : Env) : Env :=
  (n.program.tick indexed state inputs).2

theorem step_correct (n : Netlist) (state inputs : Env) :
    n.compiledStep state inputs = n.step state inputs := by
  rw [compiledStep, program_correct, indexed_correct, step]

theorem observe_correct (n : Netlist) (state inputs : Env) :
    n.compiledObserve state inputs = n.observe state inputs := by
  rw [compiledObserve, program_correct, indexed_correct, observe]

def stateAt (n : Netlist) (initial : Env) (inputs : Nat → Env) : Nat → Env
  | 0 => initial
  | k+1 => n.step (n.stateAt initial inputs k) (inputs k)

def compiledStateAt (n : Netlist) (initial : Env) (inputs : Nat → Env) : Nat → Env
  | 0 => initial
  | k+1 => n.compiledStep (n.compiledStateAt initial inputs k) (inputs k)

theorem stateAt_correct (n : Netlist) (initial : Env) (inputs : Nat → Env) (cycle : Nat) :
    n.compiledStateAt initial inputs cycle = n.stateAt initial inputs cycle := by
  induction cycle with
  | zero => rfl
  | succ k ih => rw [compiledStateAt, step_correct, ih, stateAt]

theorem trace_correct (n : Netlist) (initial : Env) (inputs : Nat → Env) (cycle : Nat) :
    n.compiledObserve (n.compiledStateAt initial inputs cycle) (inputs cycle) =
      n.observe (n.stateAt initial inputs cycle) (inputs cycle) := by
  rw [observe_correct, stateAt_correct]

end Netlist
end Verilog2Lean.Circuit
