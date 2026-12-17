import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from subprocess import CompletedProcess, TimeoutExpired

from verilog2lean.__main__ import translate
from verilog2lean.known import check, audit, reconstruct, Unsupported


class KnownTrace(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=".")
        self.addCleanup(tmp.cleanup)
        self.model = Path(tmp.name) / "Dut.lean"
        self.proof = Path(tmp.name) / "Known.lean"
        translate(["examples/counter.sv"], "counter", {}, [], False, self.model)

    def test_drift(self):
        self.model.write_text(self.model.read_text() + "\n")
        with self.assertRaisesRegex(Unsupported, "digest mismatch"):
            check(self.model, self.proof)
        self.assert_unresolved()

    def test_port_drift(self):
        path = self.model.with_suffix(".json")
        meta = json.loads(path.read_text())
        meta["inputs"][0]["width"] += 1
        path.write_text(json.dumps(meta))
        with self.assertRaisesRegex(Unsupported, "drift"):
            check(self.model, self.proof)
        self.assert_unresolved()

    def assert_unresolved(self):
        report = json.loads(self.proof.with_suffix(".json").read_text())
        self.assertEqual(report["status"], "unresolved")

    def test_incomplete_and_timeout(self):
        fresh = reconstruct(self.model)
        with patch("verilog2lean.known.reconstruct", return_value=fresh), \
                patch("verilog2lean.known.subprocess.run") as run:
            run.return_value = CompletedProcess([], 0, "")
            with self.assertRaisesRegex(Unsupported, "unresolved"):
                check(self.model, self.proof)
            self.assert_unresolved()
            run.side_effect = TimeoutExpired(["lean"], 1)
            with self.assertRaises(TimeoutExpired):
                check(self.model, self.proof)
            self.assert_unresolved()

    def test_nonstandard_dependency(self):
        lines = ["'Generated." + name + "' depends on axioms: [propext]"
                 for name in ("compiled_trace", "port_valid", "known_trace")]
        self.assertEqual(audit("\n".join(lines)), (True, []))
        self.assertFalse(audit("\n".join(lines + lines[:1]))[0])
        self.assertEqual(audit("\n".join(lines).replace("propext", "extraFact"))[1],
                         ["extraFact"])
