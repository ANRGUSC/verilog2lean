import Reader

open Verilog2Lean.Circuit Verilog2Lean.NBA.Reader

/-- This executable test neither issues nor consumes a proof certificate. -/
def main : IO Unit := do
  let some d := parse (include_str "guarded_pair.sv") | throw (IO.userError "reader rejected fixture")
  let m := d.process.lower
  let mut q := zeros
  for cycle in [0:256] do
    let u : Env := fun w i => BitVec.ofNat w (match i with
      | 1 => cycle / 128
      | 2 => cycle / 4
      | 3 => cycle / 2
      | 4 => cycle * 23 + 12
      | _ => 0)
    q := m.compiledStep q u
    IO.println s!"{cycle} {(q 8 5).toNat} {(q 8 6).toNat}"
