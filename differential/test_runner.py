"""Tests of the comparison logic independent of any EDA installation."""
from itertools import product
import unittest

from differential.run import CASES, check_ports, compare, stimulus, trace, unpack


class RunnerTests(unittest.TestCase):
    def test_reject_unknown_truncated_extra_and_out_of_range(self):
        for text in ("TRACE x", "TRACE z", "TRACE -1", "", "TRACE 2\nTRACE 1", "TRACE 256"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                trace(text, 1, 8)
        self.assertEqual(trace("TRACE 255", 1, 8), [255])

    def test_refuse_missing_pins_and_extra_choices(self):
        meta = dict(inputs=[dict(name="a", width=3, id=1)],
                    outputs=[dict(name="y", width=2, id=2)],
                    choices=[], registers=[], clock=None)
        check_ports(meta, dict(a=3), dict(y=2), False)
        with self.assertRaises(ValueError):
            check_ports(meta, dict(a=3, b=3), dict(y=2), False)
        with self.assertRaises(ValueError):
            check_ports(dict(meta, choices=[1]), dict(a=3), dict(y=2), False)
        with self.assertRaises(ValueError):
            check_ports(meta, dict(a=3), dict(y=3), False)

    def test_trace_mutation_and_phase(self):
        rows = [0, 1 << 12]
        for idx, phase in enumerate(("post", "pre", "post")):
            bad = [0, 0, 0]
            bad[idx] = 1
            with self.subTest(idx=idx), self.assertRaisesRegex(
                ValueError, f"{phase} sample {idx}, input {(idx + 1) // 2}"
            ):
                compare("sequential", "mutant", rows, [0, 0, 0], bad)

    def test_clocked_stimuli_reset_and_collision_coverage(self):
        for name in ("sequential", "memory"):
            inputs = CASES[name][0]
            rows = [unpack(r, inputs) for r in stimulus(name, sum(inputs.values()))]
            self.assertEqual(rows[0]["reset_n"], 0)
            if name == "memory":
                masks = {(r["read_addr"], r["write_en"]) for r in rows
                         if r["reset_n"] and r["read_addr"] == r["write_addr"]}
                self.assertEqual(masks, set(product(range(4), repeat=2)))


if __name__ == "__main__":
    unittest.main()
