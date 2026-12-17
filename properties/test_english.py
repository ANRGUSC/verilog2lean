from dataclasses import replace
from pathlib import Path
import unittest

from .check import emit, Unsupported
from .english import english, parse_english
from .test_check import interface


class ControlledEnglish(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.io = interface("properties/bank.sv", "bank")
        cls.fixture = Path("properties/bank.english").read_text()

    def test_identical_proof_obligations(self):
        sva = self.io.parse(Path("properties/bank.sva").read_text())
        explicit = parse_english(self.io, self.fixture)
        self.assertEqual(explicit, sva)
        self.assertEqual(emit(self.io, explicit), emit(self.io, sva))
        self.assertEqual(english(self.io, sva), self.fixture)

    def test_history_and_frame_distinctions(self):
        samples = self.io.parse("""
            assert property (@(posedge clk) 1'b1 |=> q == $past(q));
            assert property (@(posedge clk) 1'b1 |=> $stable(q));
            assert property (@(posedge clk) q == 8'hf0 |=> q == d);
            assert property (@(posedge clk) q == 8'hf0 |-> q == d);
            assert property (@(posedge clk) q == 8'hf0 |=> q == $past(d));
            assert property (@(posedge clk) q == 8'hf0 |=> q == 8'd17);
        """)
        # The wording before the check is identical apart from its label.
        same_label = [english(self.io, [replace(p, label="rule")]) for p in samples]
        self.assertEqual(len(set(same_label)), len(samples))
        canonical = english(self.io, samples)
        self.assertEqual(parse_english(self.io, canonical), samples)
        self.assertIn("the unsigned 8-bit value 240", canonical)

    def test_falling_edge(self):
        other = interface("properties/priority.sv", "priority_bank")
        ps, _ = other.discover()
        rendered = english(other, ps)
        self.assertIn("next falling edge", rendered)
        self.assertEqual(ps, parse_english(other, rendered))
        with self.assertRaises(Unsupported):
            parse_english(other, rendered.replace("next falling", "next rising"))

    def test_ambiguous_or_mistyped_text(self):
        rule = self.fixture.splitlines()[0]
        for bad in [
            rule.replace("next rising edge", "next edge"),
            rule.replace("next rising edge", "next enabled rising edge"),
            rule.replace("next rising edge", "next falling edge"),
            rule.replace("is low", "is low or changing"),
            rule.replace("is low", "is the unsigned 1-bit value 0"),
            rule.replace("8-bit", "9-bit"),
            rule.replace("value 0", "value 256"),
            rule.replace("must equal", "should eventually equal"),
            rule.replace("is low", "is sometimes low"),
            rule.replace(" is low", " must be stable"),
            rule.replace("value 0", "value 0 unless disabled"),
            rule+" Others are don't-cares.", rule+"\ntrailing text",
            rule+"\n"+rule, "", self.fixture+"// trailing comment",
            self.fixture.replace("the triggering edge.", "the previous cycle."),
        ]:
            with self.subTest(text=bad), self.assertRaises(Unsupported):
                parse_english(self.io, bad)


if __name__ == "__main__":
    unittest.main()
