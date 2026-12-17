import Verilog2Lean.Validate

/-!
Keep the register, gate, output and next-state maps in concrete data.
A function-valued fold can recompute a binding when an unrelated port is
read. Returning the two caches lets the simulator materialize them once.
-/
namespace Verilog2Lean.Circuit

@[noinline] def Program.evaluateMaps (p : Program) (state inputs : Env) : Cache × Cache :=
  let old := fill p.next inputs (fun _ r => (state r.width r.id).toNat) ∅
  let start := overlay inputs old
  let gates := fill p.gates start (fun env g => g.read env) ∅
  let env := overlay start gates
  (fill p.next zeros (fun _ r => r.read env) ∅,
   fill p.outputs zeros (fun _ o => o.read env) ∅)

def Program.cachedTick (p : Program) (state inputs : Env) : Env × Env :=
  let (next, outputs) := p.evaluateMaps state inputs
  (overlay zeros next, overlay zeros outputs)

theorem Program.cachedTick_indexed (p : Program) (state inputs : Env) :
    p.cachedTick state inputs = p.tick indexed state inputs := by
  rfl

theorem Program.cachedTick_correct (p : Program) (state inputs : Env) :
    p.cachedTick state inputs = p.tick install state inputs := by
  rw [cachedTick_indexed, indexed_correct]

end Verilog2Lean.Circuit
