"""Rewritten concurrent assertions fail at the same clock edges as the standard says."""
from pathlib import Path
import random
import tempfile
import unittest

from verilog2lean.__main__ import translate_auto
from verilog2lean.expr import Unsupported
from verilog2lean.induct import initial_values
from verilog2lean.simulate import Simulator
from verilog2lean.sva import convert

NAMES = "abc"


def expression(rng):
    x, y = rng.choice(NAMES), rng.choice(NAMES)
    return rng.choice([(x, lambda v: v[x]), (f"!{x}", lambda v: not v[x]), (f"({x} || {y})", lambda v: v[x] or v[y]),
                       (f"({x} ^ {y})", lambda v: v[x] != v[y]), (f"{x} ? {y} : !{y}", lambda v: v[y] if v[x] else not v[y])])


def sequence(rng, last_range):
    """Text and steps of a sequence. Only the last delay may be a range, unless all may."""
    text, steps, n = "", [], rng.choice((1, 1, 2, 3))
    for k in range(n):
        e, f = expression(rng)
        low = high = 0
        if k or rng.random() < .2:
            low = rng.randint(0, 2)
            high = low + (rng.randint(0, 2) if k == n-1 or not last_range else 0)
            text += f" ##{low} " if low == high else f" ##[{low}:{high}] "
        times = 1 if last_range and high > low else rng.choice((1, 1, 1, 2, 3))
        text += f"({e})" + (f"[*{times}]" if times > 1 else "")
        steps.append((low, high, f))
        steps += [(1, 1, f)]*(times-1)
    return text.strip(), steps


def ends(steps, trace, t):
    """All edges at which a match that starts at edge t can end. None marks the end of the trace."""
    now = {t}
    for low, high, f in steps:
        now = {e+d for e in now for d in range(low, high+1) if e+d < len(trace) and f(trace[e+d])}
    return now


def failure(steps, trace, t):
    """The first edge at which no match that starts at edge t is possible any more."""
    alive, k = {(0, t)}, 0
    now = {t}
    for low, high, f in steps:
        after = {e+d for e in now for d in range(low, high+1)}
        good = {e for e in after if e >= len(trace) or f(trace[e])}
        if not good:
            return max(after)
        now = good
    return None


class Concurrent(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=".")
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def model(self, body, ports="input clk, off, a, b, c"):
        source = self.dir/"dut.sv"
        source.write_text(f"module dut({ports});\n{body}\nendmodule\n")
        return translate_auto([source], "dut", {}, [], self.dir/"Dut.lean")

    def test_random_properties(self):
        rng, rows, lines = random.Random(8), [], []
        for n in range(60):
            disabled = rng.random() < .5
            off = "disable iff (off) " if disabled else ""
            right, later = sequence(rng, True)
            if rng.random() < .8:
                left, first = sequence(rng, False)
                overlap = rng.random() < .5
                lines.append(f"p{n}: assert property (@(posedge clk) {off}{left} {'|->' if overlap else '|=>'} {right});")
            else:
                first, overlap = [], True
                lines.append(f"p{n}: assert property (@(posedge clk) {off}{right});")
            rows.append((disabled, first, overlap, later))
        c = self.model("\n".join(lines))
        sim, place = Simulator(c), {r["name"]: r["id"] for k in ("inputs", "outputs") for r in c.info[k]}
        failures = 0
        for seed in range(6):
            rng = random.Random(seed)
            odds = rng.choice((.3, .6, .85))
            trace = [dict({x: int(rng.random() < odds) for x in NAMES}, off=int(rng.random() < .08)) for _ in range(60)]
            state, seen = tuple(initial_values(c)[i] for i, _ in sim.registers), []
            for v in trace:
                by_id = {place[k]: x for k, x in v.items()}
                view, state = sim.cycle(state, tuple(by_id.get(i, 1) for i, _ in sim.inputs))
                seen.append({n for n in range(len(rows)) if not view[sim.place[place[f"assert:p{n}"]]]})
            for n, (disabled, first, overlap, later) in enumerate(rows):
                expected = set()
                for t in range(len(trace)):
                    for e in (ends(first, trace, t) if first else {t}):
                        at = failure(later, trace, e + (not overlap)) if e + (not overlap) < len(trace) else None
                        if at is not None and at < len(trace) and not (disabled and any(v["off"] for v in trace[t:at+1])):
                            expected.add(at)
                with self.subTest(property=lines[n], seed=seed):
                    self.assertEqual({t for t in range(len(trace)) if n in seen[t]}, expected)
                failures += len(expected)
        self.assertGreater(failures, 500)

    def test_sampled_values_and_names(self):
        c = self.model("""default clocking @(posedge clk); endclocking
          default disable iff (off);
          sequence twice(x); x ##1 x; endsequence
          property p(x, y); twice(x) |-> y; endproperty   // not a comment: assert property (a);
          rise: assert property ($rose(a) |-> a && !$past(a)) else $error("a; b");
          kept: assert property ($stable(a) == !$changed(a));
          two: assert property (p(a, $past(a, 1))) else begin $display("x"); end
          cover property (a ##1 b);""")
        checks = {x["output"] for x in c.info["checks"]}
        self.assertEqual(checks, {"assert:rise", "assert:kept", "assert:two"})
        sim = Simulator(c)
        for run in sim.runs((), initial_values(c)):
            for view in run[3:]:
                self.assertTrue(all(view[sim.place[i]] for i, _ in sim.outputs))

    def test_the_rest_is_refused(self):
        for p in ("a |-> s_eventually b", "a |-> ##[1:$] b", "a until b", "a |-> b |-> c", "@(posedge off) a |=> @(posedge clk) b",
                  "not (a ##1 b)", "a [->2] |-> b", "a or b"):
            with self.subTest(property=p):
                with self.assertRaisesRegex(Unsupported, "concurrent assertion"):
                    self.model(f"x: assert property (@(posedge clk) {p});")

    def test_lines_keep_their_numbers(self):
        text = "module m(input clk, a);\n x: assert property (\n  @(posedge clk)\n  a |->\n  a);\n wire z;\nendmodule\n"
        new, rows = convert(text)
        self.assertEqual(new.count("\n"), text.count("\n"))
        self.assertEqual(new.split("\n")[5], " wire z;")
        self.assertEqual([r["line"] for r in rows], [2])


if __name__ == "__main__":
    unittest.main()
