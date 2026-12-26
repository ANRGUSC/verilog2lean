"""Past errors that no other test guards. docs/regression.md lists all of them."""
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from bench import run
from verilog2lean.automatic import automatic
from verilog2lean.expr import Unsupported
from verilog2lean.frontend import Options, triage


class History(unittest.TestCase):
    def test_a_diagnostic_behind_a_file_name_is_seen(self):
        """Only lines that began with the word Warning were judged."""
        for line in ("design.v:12: Warning: something nobody knows", "Warning: something nobody knows",
                     "design.sv:3:7: warning: something nobody knows"):
            with self.assertRaisesRegex(Unsupported, "something nobody knows"):
                triage(line + "\n", Options())
        triage("design.v:12: Warning: Resizing cell port a.b from 3 bits to 4 bits.\n", Options())

    def test_two_assertions_of_one_condition_keep_their_names(self):
        """Yosys merged them, and one name was lost."""
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"twice.sv"
            path.write_text("module twice(input clk, a, b); always @(posedge clk) begin\n"
                            "first: assert (a || b); second: assert (a || b); end endmodule\n")
            c, _ = automatic([str(path)], "twice", {}, [])
        self.assertEqual({x["output"] for x in c.info["checks"]}, {"assert:first", "assert:second"})

    def test_a_shared_tristate_net_is_no_conflict(self):
        """The benchmark counted three such designs as accepted despite a conflict."""
        design = dict(id="bus", file="bus.sv", repo="r", lines=1, files=["bus.sv"], top="bus", incdirs=[])
        seen = dict(front_end="yosys", errors={}, conflict=True)
        circuit = SimpleNamespace(info=dict(gates=[], registers=[], choices=[]))
        for option, grade in (("tristate", "accepted with a shared tri-state net"), ("nondet", "accepted despite a conflict")):
            meta = dict(front_end="yosys", relaxations=[dict(option=option, reason="")])
            with patch.object(run, "reference", lambda d, cache: seen), patch.object(run, "automatic", lambda *a, **k: (circuit, meta)):
                self.assertEqual(run.grade((design, 0, dict(cache=None, simulate=0)))["grade"], grade)


if __name__ == "__main__":
    unittest.main()
