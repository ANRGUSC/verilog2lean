import Nalu
theorem check (x : BitVec 32) : (Alu.step ⟨x⟩ ⟨0,0,0,false⟩).out.y = x := by rfl
