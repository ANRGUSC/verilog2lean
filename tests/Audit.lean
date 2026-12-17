import Verilog2Lean
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if (`Verilog2Lean).isPrefixOf name then
      if info.isAxiom then throwError "untrusted axiom {name}"
      if info.isTheorem then
        checked := checked + 1
        for ax in ← collectAxioms name do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "{name} depends on {ax}"
  if checked == 0 then throwError "empty theorem audit"
  logInfo m!"Audited {checked} theorem declarations including generated lemmas"
