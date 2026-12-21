import Lean.Elab.Command
import Lean.Elab.BuiltinCommand
import Compare
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Replay
def loadTerm : IO (Array Expr) := do
  let codes := (← IO.FS.readFile "ops").trimAscii.toString.splitOn "\n"
  let ops := codes.toArray.map fun line =>
    let pair := line.splitOn " "
    (mkConst (.str `KernelAIG pair[0]!), pair[1]!.toNat!)
  let buf ← IO.FS.readBinFile "term.bin"
  let mut i := 0
  let mut pool : Array Expr := Array.emptyWithCapacity 3000000
  while i < buf.size do
    let op := buf[i]!.toNat
    i := i+1
    let (f,k) := ops[op]!
    let mut e := f
    for _ in [:k] do
      let j := buf[i]!.toNat + buf[i+1]!.toNat * 256 + buf[i+2]!.toNat * 65536 + buf[i+3]!.toNat * 16777216
      i := i+4
      if f.isConstOf `KernelAIG.lit then e := mkRawNatLit j
      else e := mkApp e pool[j]!
    pool := pool.push e
  IO.FS.writeFile "stage" s!"Loaded {pool.size} shared nodes"
  return pool

def eqS (u v : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``KernelAIG.S) u v
def define (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl (.defnDecl { name, levelParams := [], type, value, hints := .regular 0, safety := .safe })

def checkCircuit : CommandElabM Unit := do
  let pool ← loadTerm
  let lines := (← IO.FS.readFile "roots").trimAscii.toString.splitOn "\n"
  if lines.length != 33 then throwError "Expected success and a 32-bit result"
  let sig := mkConst ``KernelAIG.S
  let ls := mkApp (mkConst ``List [.zero]) sig
  let mut outs := mkApp (mkConst ``List.nil [.zero]) sig
  for line in lines.tail!.reverse do
    let u := (line.splitOn " ")[0]!.toNat!
    outs := mkApp3 (mkConst ``List.cons [.zero]) sig pool[u]! outs
  let top := (lines.head!.splitOn " ")[0]!.toNat!
  define `Replay.passed sig pool[top]!
  define `Replay.latched ls outs
  IO.FS.writeFile "stage" "signals\n"
  let mut ty := mkConst ``True
  let mut pf := mkConst ``True.intro
  for line in lines.reverse do
    let ids := (line.splitOn " ").map (fun s => s.toNat!)
    let t := eqS pool[ids[0]!]! pool[ids[1]!]!
    pf := mkApp4 (mkConst ``And.intro) t ty pool[ids[2]!]! pf
    ty := mkApp2 (mkConst ``And) t ty
  IO.println "Checking full DAG"
  define `Replay.checked ty pf
  IO.FS.writeFile "stage" "joining\n"
  let wanted := mkApp2 (mkConst ``And)
    (eqS (mkConst `Replay.passed) (mkConst ``KernelAIG.o))
    (mkApp3 (mkConst ``KernelAIG.checkFrom) (mkConst `Replay.latched) (mkRawNatLit 0) (mkRawNatLit 32))
  liftCoreM <| addDecl (.thmDecl {name := `Replay.bound, levelParams := [], type := wanted, value := mkConst `Replay.checked})
  IO.FS.writeFile "stage" "checked\n"
end Replay
