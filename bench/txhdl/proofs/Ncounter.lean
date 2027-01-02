import Ncounter
theorem check (x : BitVec 3) : (Counter.step ⟨x⟩ ⟨1, false⟩).state.n = x + 1#3 := by rfl
