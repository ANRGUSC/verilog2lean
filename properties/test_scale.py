from collections import Counter
from itertools import permutations
import unittest

from .scale import WIDTHS, LABELS, SOURCE, THEOREMS, digest, expected_sva, schedule, stats, summarize, validate


class Scaling(unittest.TestCase):
    def test_position_and_carryover_balance(self):
        block = schedule(6)
        self.assertEqual(schedule(12), block + block)
        for seq in [*block, *zip(*block)]:
            self.assertEqual(sorted(seq), list(WIDTHS))
        pairs = Counter(pair for seq in block for pair in zip(seq, seq[1:]))
        self.assertEqual(pairs, Counter(permutations(WIDTHS, 2)))
        for a, b in zip(block[::2], block[1::2]):
            self.assertEqual(a, list(reversed(b)))
        with self.assertRaises(ValueError):
            schedule(0)

    def test_dispersion(self):
        self.assertEqual(stats([1, 2, 4, 9]), {"median": 3, "mad": 1.5, "max": 9})
        self.assertEqual(stats([3]), {"median": 3, "mad": 0, "max": 3})
        for invalid in ([], [0], [float("inf")], [float("nan")], [None]):
            with self.assertRaises(ValueError):
                stats(invalid)

    def test_incomplete_and_drift(self):
        rows = [dict(trial=t, width=w, sha256={"model": str(w)}, proof_bytes=20,
                     lean_seconds=1, sat_seconds=1, sat_setup_seconds=0.1, yosys="test",
                     lean_process_seconds=2, sat_process_seconds=2,
                     lean_peak_child_rss_kib=30, sat_peak_child_rss_kib=5)
                for t, order in enumerate(schedule(2), 1) for w in order]
        self.assertEqual(len(summarize(2, rows)), len(WIDTHS))
        for bad in (rows[:-1], list(reversed(rows)), rows + [rows[-1]],
                    [*rows[:-1], dict(rows[-1], sha256={"model": "changed"})]):
            with self.assertRaises(ValueError):
                summarize(2, bad)

    def test_missing_obligations(self):
        h = "a" * 64
        meta = dict(top="bank", parameters={"W": 8}, netlist_sha256=h, creator="test",
                    sources=[dict(path=str(SOURCE), sha256=h)])
        report = dict(frontend=meta, status="checked", language="inferred", discovery_skips=[],
                      lean_exit=0, audit_pass=True, unexpected_axioms=[],
                      assertions=[dict(label=k) for k in LABELS],
                      expected=THEOREMS, audited=THEOREMS, proof_sha256=h, model_sha256=h,
                      normalized_sha256=digest(expected_sva(8).encode()), english_sha256=h,
                      seconds=1, peak_child_rss_kib=2)
        checks = [dict(rule=i, holds=True, enabled=True) for i in range(1, 4)]
        sat = dict(status="checked", results=checks, top="bank", yosys="test", netlist_sha256=h,
                   normalized_sha256=report["normalized_sha256"], proof_sha256=h,
                   observer_sha256=h, lean_seconds=1, lean_peak_child_rss_kib=2)
        validate(8, h, report, sat)
        for changes in (dict(audited=THEOREMS[:-1]), dict(language="sva"),
                        dict(assertions=report["assertions"][:-1]), dict(audit_pass=False),
                        dict(discovery_skips=["q"]), dict(normalized_sha256=h)):
            with self.assertRaises(ValueError):
                validate(8, h, {**report, **changes}, sat)
        for results in (checks[:-1], [*checks[:-1], dict(checks[-1], enabled=False)],
                        [*checks[:-1], dict(checks[-1], holds=False)], [checks[0]] * 3):
            with self.assertRaises(ValueError):
                validate(8, h, report, dict(sat, results=results))
        with self.assertRaises(ValueError):
            validate(16, h, report, sat)


if __name__ == "__main__":
    unittest.main()
