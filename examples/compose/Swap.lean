import PipelineSwapped
import Pipeline
import PipelineFifo
import FunnelSwapped
import Funnel

/-! # One proof for all implementations

`pipeline` and `funnel` in Verilog2Lean/Compose.lean are proved once, for all components that meet
the contracts. Each theorem below uses one of them with other blocks. The proofs differ only in the names
of the block contracts. The files that are imported here come from the RTL, see check.sh. -/

open Verilog2Lean Verilog2Lean.Circuit Verilog2Lean.Induct Verilog2Lean.Compose

namespace Swap

/-! ## The function -/

/-- Both implementations compute 3x + 1, which fits into ten bits. -/
theorem scale : (∀ x, (ScaleWires.f x).toNat = 3 * x.toNat + 1) ∧ ∀ x, (ScaleSteps.f x).toNat = 3 * x.toNat + 1 := by
  constructor <;> (intro x; revert x; decide +kernel)

/-! ## The flat circuits, as translated from the top module -/

/-- A ring with a count, wires, one register. -/
theorem first : Pipeline.block.comp.Meets (stage 9 ScaleWires.f) :=
  Pipeline.refines.meets (pipeline FifoCount.contract ScaleWires.contract SlotHalf_W10.contract)

/-- Only the FIFO is another one: two positions with a wrap bit, no count. -/
theorem second : PipelineFifo.block.comp.Meets (stage 9 ScaleWires.f) :=
  PipelineFifo.refines.meets (pipeline FifoWrap.contract ScaleWires.contract SlotHalf_W10.contract)

/-- All three blocks are other ones: the wrap bit, two registers for the function, a skid buffer. -/
theorem third : PipelineSwapped.block.comp.Meets (stage 12 ScaleSteps.f) :=
  PipelineSwapped.refines.meets (pipeline FifoWrap.contract ScaleSteps.contract SlotSkid_W10.contract)

/-- Two streams meet in a merge without a register for words. -/
theorem fourth : Funnel.block.comp.Meets (join 8 8 ScaleSteps.f ScaleSteps.f) :=
  Funnel.refines.meets (funnel FifoCount_A2.contract FifoWrap_A2.contract MergeTurns.contract ScaleSteps.contract SlotSkid_W10.contract)

/-- The merge is another one, with a register and another way to take turns. -/
theorem fifth : FunnelSwapped.block.comp.Meets (join 9 9 ScaleSteps.f ScaleSteps.f) :=
  FunnelSwapped.refines.meets (funnel FifoCount_A2.contract FifoWrap_A2.contract MergeRegister.contract ScaleSteps.contract SlotSkid_W10.contract)

/-! ## The remaining combinations, as connected blocks -/

example : (FifoCount.block.comp ⋙ ScaleWires.block.comp ⋙ SlotSkid_W10.block.comp).Meets (stage 10 ScaleWires.f) :=
  pipeline FifoCount.contract ScaleWires.contract SlotSkid_W10.contract
example : (FifoCount.block.comp ⋙ ScaleSteps.block.comp ⋙ SlotHalf_W10.block.comp).Meets (stage 11 ScaleSteps.f) :=
  pipeline FifoCount.contract ScaleSteps.contract SlotHalf_W10.contract
example : (FifoCount.block.comp ⋙ ScaleSteps.block.comp ⋙ SlotSkid_W10.block.comp).Meets (stage 12 ScaleSteps.f) :=
  pipeline FifoCount.contract ScaleSteps.contract SlotSkid_W10.contract
example : (FifoWrap.block.comp ⋙ ScaleWires.block.comp ⋙ SlotSkid_W10.block.comp).Meets (stage 10 ScaleWires.f) :=
  pipeline FifoWrap.contract ScaleWires.contract SlotSkid_W10.contract
example : (FifoWrap.block.comp ⋙ ScaleSteps.block.comp ⋙ SlotHalf_W10.block.comp).Meets (stage 11 ScaleSteps.f) :=
  pipeline FifoWrap.contract ScaleSteps.contract SlotHalf_W10.contract

/-! ## What the contract says about the RTL

The same for the first pipeline, spelled out. `s` is any state of the registers at the start and `u` any
input in every cycle. `inputs` and `outputs` list the words that have passed since the last reset. -/

section
variable (s : Env) (u : Nat → Env)
abbrev reset := resets 2 true (trace Pipeline.design s u)
abbrev input : Chan (BitVec 8) := chan Pipeline.design s u Pipeline.x 8
abbrev output : Chan (BitVec 10) := chan Pipeline.design s u Pipeline.y 10

/-- At any time after a reset, what left is a beginning of what entered, with the function applied to
each word, and at most 9 words are missing. This needs no assumption about sender and receiver. -/
theorem safe (t : Nat) (h : Since (reset s u) t) :
    log (reset s u) (output s u) t <+: (log (reset s u) (input s u) t).map ScaleWires.f ∧
    (log (reset s u) (input s u) t).length ≤ (log (reset s u) (output s u) t).length + 9 :=
  have c := (Block.meets_iff Pipeline.shape Pipeline.proper).mp first s u
  ⟨c.order t h, c.bounded t h⟩

/-- If the sender holds its offers and the receiver does not refuse forever, then every word on offer
after the last reset enters, and leaves some day in its place, as `f` of it. -/
theorem live {r : Nat} (last : Settled (reset s u) r) (holds : ∀ t, r < t → Held (reset s u) (input s u) t)
    (willing : Willing (output s u)) {n : Nat} (later : r < n) (offer : (input s u).valid n = true) :
    ∃ m k, n ≤ m ∧ m < k ∧ (input s u).fire m = true ∧ (input s u).data m = (input s u).data n ∧
      (log (reset s u) (output s u) k)[(log (reset s u) (input s u) m).length]? = some (ScaleWires.f ((input s u).data n)) :=
  ((Block.meets_iff Pipeline.shape Pipeline.proper).mp first s u).response last holds willing later offer
end

#print axioms scale
#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms fifth
#print axioms safe
#print axioms live
end Swap
