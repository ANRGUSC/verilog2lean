"""Discovered invariants must be real, and Lean must reject a false claim."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest

from verilog2lean.__main__ import translate_auto
from verilog2lean.expr import Unsupported
from verilog2lean import invariants
from verilog2lean.replay import rebuild

SOURCE = Path("examples/arbiter.sv")


class Invariants(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=".")
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def model(self, text):
        source, out = self.dir/"dut.sv", self.dir/"Dut.lean"
        source.write_text(text)
        translate_auto([source], "arbiter", {}, [], out)
        return out

    def claims(self, text):
        out = self.dir/"Proof.lean"
        result = invariants.check(self.model(text), out)
        self.assertEqual(result["status"], "checked")
        return {r["assertion"] for r in result["claims"]} - {None}, set(result["unproved_assertions"])

    def test_all_assertions(self):
        proved, unproved = self.claims(SOURCE.read_text())
        self.assertEqual(proved, {"assert:single_grant", "assert:granted_only_while_serving", "assert:bounded"})
        self.assertFalse(unproved)

    def test_faults_break_the_matching_assertion(self):
        text = SOURCE.read_text()
        faults = {"assert:bounded": ("age == 9", "age == 10"),
                  "assert:single_grant": ("3'b010 : 3'b100", "3'b010 : 3'b110"),
                  "assert:granted_only_while_serving": ("phase <= DRAIN;\n                grant <= 0;", "phase <= DRAIN;")}
        for name, (old, new) in faults.items():
            self.assertEqual(text.count(old), 1)
            with self.subTest(name=name):
                self.assertIn(name, self.claims(text.replace(old, new))[1])

    def test_kernel_rejects_a_false_invariant(self):
        c, _ = rebuild(self.model(SOURCE.read_text()))
        explorer = invariants.Explorer(c)
        found = explorer.discover()
        target = next(r for r in found if "age" in explorer.describe(r["group"], r["values"]))
        target["values"] = {v for v in target["values"] if v != 9}
        text, _, _ = invariants.document(SimpleNamespace(
            c=c, explorer=explorer, behaviour=None, reset=None, reset_text=None, exact=[target], goals=[], assertions=list))
        proof = self.dir/"False.lean"
        proof.write_text(text)
        env = dict(os.environ, LEAN_PATH=str(Path(".lake/build/lib/lean").absolute()))
        p = subprocess.run(["lean", str(proof)], env=env, capture_output=True, text=True, timeout=120)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("claim_1_kept", p.stdout)
        self.assertIn("decide", p.stdout)


if __name__ == "__main__":
    unittest.main()
