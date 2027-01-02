import Xcounter
open Verilog2Lean.Circuit Generated
set_option maxRecDepth 16000
theorem check (x : BitVec 3) :
    design.step (write zeros 3 4 x.toNat) (write zeros 1 3 1) 3 4 = x + 1#3 := by
  calc
    _ = BitVec.ofNat 3 (BitVec.ofNat 3 (BitVec.ofNat 3 (BitVec.ofNat 3 x.toNat).toNat + 1#3).toNat).toNat := by rfl
    _ = _ := by
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
