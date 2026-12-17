import Reader
import Verilog2Lean.Logic

namespace Verilog2Lean.NBA.Reader
open Circuit

def Design.inputs (d : Design) : List (Nat × Nat) :=
  (d.ports.filter (fun p => !p.writable)).map fun p => (p.key.width,p.key.id)

/-- The known-value interpretation agrees directly with the source event queue. -/
theorem known_trace (d : Design) (wiring : d.process.lower.valid d.inputs)
    (q : Env) (u : Nat → Env) (n : Nat) :
    let code := d.process.lower
    let s := Logic.stateAt code (Logic.liftEnv q) (Logic.liftEnv ∘ u) n
    s = Logic.liftEnv (d.process.stateAt q u n) ∧
    (Logic.tick code s (Logic.liftEnv (u n))).2 =
      Logic.liftEnv (d.process.observe (d.process.stateAt q u n)) := by
  obtain ⟨hs, ho⟩ := Logic.trace_known d.process.lower wiring q u n
  rw [state_correct] at hs
  rw [trace_correct] at ho
  exact ⟨hs, ho⟩

end Verilog2Lean.NBA.Reader
