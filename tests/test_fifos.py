"""Queues in many styles: the order of their words is proved, and a broken one gets no such claim."""
import json
from pathlib import Path
import re
import tempfile
import unittest

from verilog2lean.__main__ import translate_auto
from verilog2lean.expr import Unsupported
from verilog2lean.frontend import Options
from verilog2lean.interfaces import build
from verilog2lean.invariants import Findings, check
from verilog2lean.replay import rebuild

STYLES = Path("tests/fifos/styles.sv")
NAMES = re.findall(r"^module (\w+)", STYLES.read_text(), re.M)
# Only its users keep this one from losing words, so nothing holds without an assumption.
TRUSTING = "fifo_trusting"


class Fifos(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=".")
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def queues(self, source, name):
        found = Findings(translate_auto([source], name, {}, [], self.dir/"Dut.lean"), seconds=40)
        self.assertIsNone(found.trouble)
        return [q["text"] for q, _ in found.behaviour.queues] if found.behaviour else []

    def test_every_style(self):
        self.assertEqual(len(NAMES), 16)
        for name in NAMES:
            with self.subTest(name=name):
                queues = self.queues(STYLES, name)
                if name == TRUSTING:
                    self.assertEqual(queues, [])
                    continue
                self.assertEqual(len(queues), 1, queues)
                self.assertRegex(queues[0], r": (din|d) enters if .* leaves if .*, in order")

    def test_lean_accepts_each_kind(self):
        for name in ("fifo_shift_in", "fifo_bypass", "fifo_one_slot_free"):     # A line, a ring, and no invariant.
            with self.subTest(name=name):
                model = self.dir/"Dut.lean"
                translate_auto([STYLES], name, {}, [], model)
                result = check(model, self.dir/"Proof.lean")
                self.assertEqual(sum(r["kind"] == "queue" for r in result["claims"]), 1)

    def test_no_claim_for_broken_ones(self):
        faults = {"fifo_wide_pointers": ("mem[w[A-1:0]] <= din", "mem[w[A-1:0]] <= w[0] ? din : {din[W-1:1], 1'b0}"),
                  "fifo_shift_in": ("k < N; k = k + 1) mem[k] <= mem[k-1]", "k < N-1; k = k + 1) mem[k] <= mem[k-1]"),
                  "fifo_shift_out": ("if (put) mem[n - take] <= din", "if (put) mem[n] <= din"),
                  "fifo_skid": ("a <= b; bv <= 0;", "a <= din; bv <= 0;"),
                  "fifo_output_stage": ("load = some && (!qv || pop)", "load = some"),
                  "fifo_bypass": ("dout = n == 0 ? din : mem[r]", "dout = mem[r]")}
        text = STYLES.read_text()
        for name, (old, new) in faults.items():
            start = text.index(f"module {name} ")
            stop = text.index("endmodule", start)
            body = text[start:stop]
            self.assertIn(old, body)
            source = self.dir/"broken.sv"
            source.write_text(body.replace(old, new) + "endmodule\n")
            with self.subTest(name=name):
                whole = [q for q in self.queues(source, name) if re.search(r"din enters .* dout leaves", q)]
                self.assertEqual(whole, [])

    def test_a_trusting_one_inside_its_checker(self):
        c, meta, checker = build([str(STYLES)], TRUSTING, {}, [], self.dir/"rules.sv", Options())
        found = Findings(c, seconds=40)
        self.assertEqual(len(found.behaviour.queues), 1)
        self.assertEqual({r.name for r in checker.rules}, {x[7:] for x in found.assertions()})


if __name__ == "__main__":
    unittest.main()
