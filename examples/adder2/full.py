"""Specialize a proof to the generated port IDs and gate banks."""
from pathlib import Path
import json

model = Path("build/Full.lean")
meta = json.loads(model.with_suffix(".json").read_text())
def port(bank, name, width):
    row, = [p for p in meta[bank] if p["name"] == name]
    assert row["width"] == width
    return row["id"]

a, b = [port("inputs", n, 2) for n in ("a", "b")]
out = port("outputs", "sum", 3)
print(model.read_text())
print(f"""
namespace Generated
set_option linter.unusedSimpArgs false
theorem full_sum (s i : Env) :
    (design.compiledObserve s i 3 {out}).toNat =
      (i 2 {a}).toNat + (i 2 {b}).toNat := by
  rw [Netlist.observe_correct]
  simp [-BitVec.toNat_add, -BitVec.toNat_setWidth, Netlist.observe,
    Netlist.step, Program.tick, Program.wires, Netlist.source, design,
    bank_gates, bank_next, bank_outputs, gates0, outputs0,
    install, write, Binding.source, Expr.eval, Binary.apply, Cmp.apply]
  all_goals
    generalize i 2 {a} = x
    generalize i 2 {b} = y
    revert x y
    decide +kernel
#print axioms full_sum
end Generated
""")
