import Xblinky
open Verilog2Lean.Circuit Generated
theorem check : design.step (write zeros 32 3 99999999) zeros 32 3 = 0#32 := by rfl
