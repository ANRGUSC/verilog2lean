import tempfile
import unittest
from pathlib import Path

from verilog2lean.frontend import elaborate
from verilog2lean.lower import Circuit, Unsupported
from .check import Interface, audit, emit, prove


def interface(source, top):
    m, _ = elaborate([source], top, {}, [])
    return Interface(Circuit(m).build())


class Assertions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.io = interface("properties/bank.sv", "bank")
        cls.good = Path("properties/bank.sva").read_text()

    def check_round_trip(self, io, ps):
        self.assertEqual(ps, io.parse("\n".join(map(io.render, ps))))
        code, expected = emit(io, ps)
        self.assertEqual(len(expected), 1+2*len(ps))
        for name in expected:
            self.assertIn("#print axioms "+name+"\n", code)

    def test_explicit(self):
        ps = self.io.parse(self.good)
        self.assertEqual(len(ps), 5)
        self.check_round_trip(self.io, ps)

    def test_inference_priorities(self):
        for io, conditions in [
            (self.io, [[("rst_n", 0)], [("rst_n", 1), ("load", 0)],
                       [("rst_n", 1), ("load", 1)]]),
            (interface("properties/priority.sv", "priority_bank"),
             [[("write_en", 1), ("clear", 1)], [("write_en", 0)],
              [("clear", 0), ("write_en", 1)]])
        ]:
            ps, skipped = io.discover()
            self.assertEqual(skipped, [])
            self.assertEqual([[(t.name, t.value) for t in p.trigger] for p in ps], conditions)
            self.check_round_trip(io, ps)

    def test_reject(self):
        for expr in ["rst_n |-> $stable(q)", "load |-> q == $past(d)",
                     "d |=> q == 8'd0", "load |-> q == 8'd256",
                     "rst_n |=> q == 1'd0", "clk |-> accepted",
                     "load || rst_n |-> accepted", "load |-> ##1 accepted",
                     "load && !load |=> q == d", "load |=> q == $past(accepted)",
                     "load |=> q == $past(d,2)", "load |=> q == q",
                     "rst_n |=> d == 8'd0", "x |=> !accepted", "1'b0 |=> !accepted",
                     "load |=> $stable(clk)", "rst_n |=> q == 8'bx",
                     "disable iff (!rst_n) load |=> q == $past(d)"]:
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                self.io.parse(f"assert property (@(posedge clk) {expr});")
        for text in [self.good + self.good, "// comment", self.good + "garbage",
                     self.good.replace("posedge", "negedge"),
                     self.good.replace("clk", "rst_n")]:
            with self.assertRaises(ValueError):
                self.io.parse(text)

    def test_fail_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp)
            report = dest / "report.json"
            report.write_text('{"status":"checked"}')
            bad = dest / "miss.sva"
            bad.write_text("missing")
            with self.assertRaises(Unsupported):
                prove([Path("properties/bank.sv")], "bank", bad, dest)
            self.assertIn('"status": "unresolved"', report.read_text())

    def test_coverage_is_an_obligation(self):
        prop = "assert property (@(posedge clk) q == 8'd0 && !load && rst_n |=> $stable(q));"
        _, names = emit(self.io, self.io.parse(prop))
        self.assertIn("fires_1", names)
        with self.assertRaises(Unsupported):
            emit(self.io, self.io.parse(prop.replace("q == 8'd0", "accepted")))

    def test_refutation_assignment(self):
        ps = self.io.parse(Path("properties/incorrect.sva").read_text())
        vals = {"d": 42, "load": 1, "rst_n": 0}
        _, names = emit(self.io, ps, vals)
        self.assertEqual(["compiled_trace", "notAlways_1"], names)
        for bad in [{}, dict(vals, d=-1), dict(vals, d=256), dict(vals, d=False),
                    dict(vals, clk=1), dict(vals, q=8)]:
            with self.subTest(bad=bad), self.assertRaises(Unsupported):
                emit(self.io, ps, bad)

    def test_clock_as_data(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            src = Path(tmp) / "bad.sv"
            src.write_text("module bad(input clk, output reg q); always @(posedge clk) q <= clk; endmodule")
            with self.assertRaisesRegex(Unsupported, "clock used as data"):
                interface(src, "bad")

    def test_dependency_audit(self):
        line = "'Generated.always_1' does not depend on any axioms\n"
        self.assertTrue(audit(line, ["always_1"])["audit_pass"])
        self.assertFalse(audit(line, ["always_1", "fires_1"])["audit_pass"])
        self.assertFalse(audit(line + line, ["always_1"])["audit_pass"])
        self.assertFalse(audit("'Generated.always_1' depends on axioms: [unknown]",
                               ["always_1"])["audit_pass"])


if __name__ == "__main__":
    unittest.main()
