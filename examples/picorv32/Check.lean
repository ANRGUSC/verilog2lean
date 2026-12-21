import Replay
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
run_cmd Replay.checkCircuit
open Machine.RiscV RV2Lean KernelAIG
namespace Replay
theorem execution (x y : BitVec 32) (other : Nat → Bool) (seed : Nat) (s : State) :
    passed (extend x y other) = true ∧
    Correct CBigger.image (enter 0x80010000 (PicoMax.loaded x).toNat
      (PicoMax.loaded y).toNat seed s)
      (wordAt (fun j => (latched[j]?).getD z) (extend x y other)).toNat :=
  checkedList latched passed bound x y other seed s
#print axioms Replay.execution
end Replay
