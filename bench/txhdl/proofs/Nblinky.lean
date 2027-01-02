import Nblinky
theorem check : (Blinky.step ⟨99999999⟩ ⟨false⟩).state.count = 0#32 := by rfl
