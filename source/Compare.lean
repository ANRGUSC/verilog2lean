import Reader

open Verilog2Lean.Circuit Verilog2Lean.NBA.Reader

/-- This executable test neither issues nor consumes a proof certificate. -/
def main : IO Unit := do
  let some d := parse (include_str "guarded_pair.sv") | throw (IO.userError "reader rejected fixture")
  let m := d.process.lower
  let mut prev := 0
  let mut acc := 0
  for cycle in [0:256] do
    let u : Env := fun w i => BitVec.ofNat w (match i with
      | 1 => cycle / 128
      | 2 => cycle / 4
      | 3 => cycle / 2
      | 4 => cycle * 23 + 12
      | _ => 0)
    -- Materialize both registers before advancing, rather than retaining a
    -- chain of functions that reevaluates older clocks on every read.
    let q : Env := fun w i => BitVec.ofNat w (if i == 5 then prev else if i == 6 then acc else 0)
    let t := m.compiledStep q u
    prev := (t 8 5).toNat
    acc := (t 8 6).toNat
    IO.println s!"{cycle} {prev} {acc}"
