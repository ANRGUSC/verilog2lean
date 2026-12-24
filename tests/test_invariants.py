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
        self.assertTrue(all(x["checked"] for x in result["failures"]))
        proved = {r["assertion"] for r in result["claims"] if r["kind"] != "failure"} - {None}
        return proved, {x["assertion"] for x in result["failures"]}, set(result["unproved_assertions"])

    def test_all_assertions(self):
        proved, failed, unproved = self.claims(SOURCE.read_text())
        self.assertEqual(proved, {"assert:single_grant", "assert:granted_only_while_serving", "assert:bounded"})
        self.assertFalse(failed | unproved)

    def test_faults_break_the_matching_assertion(self):
        text = SOURCE.read_text()
        faults = {"assert:bounded": ("age == 9", "age == 10"),
                  "assert:single_grant": ("3'b010 : 3'b100", "3'b010 : 3'b110"),
                  "assert:granted_only_while_serving": ("phase <= DRAIN;\n                grant <= 0;", "phase <= DRAIN;")}
        for name, (old, new) in faults.items():
            self.assertEqual(text.count(old), 1)
            with self.subTest(name=name):
                proved, failed, unproved = self.claims(text.replace(old, new))
                self.assertIn(name, failed)
                self.assertNotIn(name, proved | unproved)

    def test_a_run_must_meet_the_assumptions(self):
        """A failure that needs a forbidden input is no failure."""
        text = SOURCE.read_text().replace("age == 9", "age == 10")
        end = text.rindex("endmodule")
        text = text[:end] + "always @(posedge clk) assume (request == 0);\n" + text[end:]
        proved, failed, _ = self.claims(text)
        self.assertNotIn("assert:bounded", failed)
        self.assertIn("assert:bounded", proved)

    def test_kernel_rejects_a_false_failure(self):
        """A changed input value no longer leads to the failure."""
        c, _ = rebuild(self.model(SOURCE.read_text().replace("age == 9", "age == 10")))
        found = invariants.Findings(c)
        text, _, _ = invariants.document(found)
        request = next(r["id"] for r in c.info["inputs"] if r["name"] == "request")
        start = text.index("def failure_1 : Run")
        stop = text.index("def failure_1_always", start)
        import re
        run = re.sub(rf"⟨3, {request}, [0x]*[0-9a-f]+⟩", f"⟨3, {request}, 0⟩", text[start:stop])
        self.assertNotEqual(run, text[start:stop])
        proof = self.dir/"False.lean"
        proof.write_text(text[:start] + run + text[stop:])
        env = dict(os.environ, LEAN_PATH=str(Path(".lake/build/lib/lean").absolute()))
        p = subprocess.run(["lean", "-s", "64000", str(proof)], env=env, capture_output=True, text=True, timeout=200)
        self.assertNotEqual(p.returncode, 0)

    def test_kernel_rejects_a_false_invariant(self):
        c, _ = rebuild(self.model(SOURCE.read_text()))
        explorer = invariants.Explorer(c)
        found = explorer.discover()
        target = next(r for r in found if "age" in explorer.describe(r["group"], r["values"]))
        target["values"] = {v for v in target["values"] if v != 9}
        text, _, _ = invariants.document(SimpleNamespace(
            c=c, explorer=explorer, behaviour=None, reset=None, reset_text=None, exact=[target], goals=[], failures=[],
            assertions=list))
        proof = self.dir/"False.lean"
        proof.write_text(text)
        env = dict(os.environ, LEAN_PATH=str(Path(".lake/build/lib/lean").absolute()))
        p = subprocess.run(["lean", str(proof)], env=env, capture_output=True, text=True, timeout=120)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("claim_1_kept", p.stdout)
        self.assertIn("decide", p.stdout)


if __name__ == "__main__":
    unittest.main()
