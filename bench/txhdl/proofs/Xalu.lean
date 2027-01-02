import Xalu
open Verilog2Lean.Circuit Generated
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
theorem check (x : BitVec 32) :
    design.observe (write zeros 32 6 x.toNat) zeros 32 41 = x := by
  change BitVec.ofNat 32 (BitVec.ofNat 32 (BitVec.ofNat 32 x.toNat).toNat).toNat = _
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
