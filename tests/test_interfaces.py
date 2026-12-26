import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

from verilog2lean.interfaces import build, relabel
from verilog2lean.invariants import Findings

ROOT = Path(__file__).resolve().parents[1]
HERE = Path(__file__).parent/"interfaces"


class Interfaces(unittest.TestCase):
    def rules(self, name, **params):
        """Proved and failed rules of the design, and the rules left open."""
        with TemporaryDirectory() as tmp:
            c, _, checker = build([str(HERE/f"{name}.sv")], name, params, [], Path(tmp)/f"{name}_rules.sv")
        found = Findings(c, seconds=30, exact=0)
        short = lambda names: {n.removeprefix("assert:") for n in names}
        self.assertEqual(short(found.assertions()) | short(found.open) | short(r.name for r, _ in found.failures),
                         {r.name for r in checker.rules if r.design})
        self.assertTrue(all(proof for _, proof in found.failures))
        return short(found.assertions()), short(r.name for r, _ in found.failures), short(found.open)

    def test_a_stream_keeps_a_waiting_word(self):
        proved, failed, left = self.rules("stage")
        self.assertEqual((failed, left), (set(), set()))
        self.assertIn("m_axis_tdata_stable", proved)
        proved, failed, left = self.rules("stage", KEEP=0)
        self.assertEqual(failed, {"m_axis_tdata_stable", "m_axis_tlast_stable"})
        self.assertIn("m_axis_stays", proved)

    def test_answers_belong_to_requests(self):
        proved, failed, left = self.rules("lite")
        self.assertEqual((failed, left), (set(), set()))
        proved, failed, left = self.rules("lite", WAIT=0)
        self.assertEqual((failed, left), ({"axi_b_answers"}, set()))
        proved, failed, left = self.rules("wb")
        self.assertEqual((failed, left), (set(), set()))
        proved, failed, left = self.rules("wb", ONCE=0)
        self.assertEqual((failed, left), ({"wb_i_answers"}, set()))

    def test_the_command_replays_a_failure_on_the_source(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)/"Lite.lean"
            p = subprocess.run([sys.executable, "-m", "verilog2lean.interfaces", str(HERE/"lite.sv"), "--top", "lite", "-P", "WAIT=0",
                                "--out", str(out)], cwd=ROOT, capture_output=True, text=True, env=dict(os.environ))
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            self.assertIn("FAILS   bvalid only answers a write", p.stdout)
            report = json.loads((Path(tmp)/"LiteProof.json").read_text())
            failure, = report["failures"]
            self.assertTrue(failure["checked"])
            self.assertEqual(failure["simulator"]["status"], "confirmed" if shutil.which("iverilog") else "no simulator")
            # The bench alone does not decide: on the correct design the same inputs break nothing.
            if shutil.which("iverilog"):
                from verilog2lean.confirm import confirm
                from verilog2lean.replay import rebuild
                c, meta = rebuild(out)
                rules = Path(tmp)/"right_rules.sv"
                rules.write_text((Path(tmp)/"lite_rules.sv").read_text().replace(".WAIT(0)", ".WAIT(1)"))
                failure["source"] = failure["source"].replace("lite_rules.sv", "right_rules.sv")
                says = confirm(c.info, [str(HERE/"lite.sv"), str(rules)], "lite_rules", {}, [], [], failure)
                self.assertEqual(says["status"], "not confirmed")

    def test_rules_keep_their_place_after_sv2v(self):
        """The converter drops the names of assertions, but not their order."""
        rules = [SimpleNamespace(check=f"assert:r{n}", design=design) for n, design in enumerate((True, False, True))]
        old = dict(flavor="assert", src="converted.v:5.1-5.9", output="assert:$own")
        checks = [dict(flavor=f, src=f"converted.v:{n}0.1-{n}0.9", output=f"assert:$assert${n}") for n, f in ((3, "assert"), (2, "assume"), (1, "assert"))]
        relabel(rules, [*checks, old])
        self.assertEqual([r.check for r in rules], ["assert:$assert$1", "assert:$assert$2", "assert:$assert$3"])
        rules[0].check = "assert:r0"
        relabel(rules[:2], [*checks, old])     # Another number or order: nothing is guessed.
        self.assertEqual(rules[0].check, "assert:r0")


if __name__ == "__main__":
    unittest.main()
