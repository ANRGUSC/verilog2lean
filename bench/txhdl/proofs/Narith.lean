import Narith
theorem check (x y : BitVec 8) : (Arith.step Arith.init ⟨x,y,false⟩).state.prod = x * y := by rfl
