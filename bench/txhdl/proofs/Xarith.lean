import Xarith
open Verilog2Lean.Circuit Generated
set_option maxRecDepth 16000
theorem check (x y : BitVec 8) :
    design.step zeros (write (write zeros 8 3 x.toNat) 8 4 y.toNat) 8 8 = x * y := by
  change BitVec.ofNat 8 (BitVec.ofNat 8 (BitVec.ofNat 8 x.toNat * BitVec.ofNat 8 y.toNat).toNat).toNat = _
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
