"""The inductive prover: both encoders agree, facts are real, and Lean rejects wrong proofs."""
import os
from pathlib import Path
import random
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from verilog2lean import induct, inductive
from verilog2lean.__main__ import translate_auto
from verilog2lean.blast import emit
from verilog2lean.clock import clock
from verilog2lean.induct import Coder, Fact, HELPERS, Option, Prover, Result, finish, lean as lean_text, term
from verilog2lean.invariants import Findings, document, verify
from verilog2lean.refute import lean_steps, solve
from verilog2lean.replay import rebuild

FIFO = """module dut(input clk, input rst, input push, input pop, input [3:0] din,
  output [3:0] dout, output full, output empty);
  reg [3:0] mem [0:3]; reg [1:0] wptr, rptr; reg [2:0] count;
  assign full = count == 4; assign empty = count == 0; assign dout = mem[rptr];
  wire put = push & ~full, take = pop & ~empty;
  always @(posedge clk) begin
    if (put) mem[wptr] <= din;
    if (rst) begin wptr <= 0; rptr <= 0; count <= 0; end
    else begin
      if (put) wptr <= wptr + 1;
      if (take) rptr <= rptr + 1;
      count <= count + put - take;
    end
  end
endmodule
"""
ENV = dict(os.environ, LEAN_PATH=str(Path(".lake/build/lib/lean").absolute()))
BINARY = ["and", "or", "xor", "add", "sub", "mul", "shl", "lshr", "ashr"]


def lean(text, directory):
    path = Path(directory)/"Check.lean"
    path.write_text(text)
    return subprocess.run(["lean", "-DwarningAsError=true", "-s", "64000", str(path)], env=ENV,
                          capture_output=True, text=True, timeout=300)


def random_term(rng, w, depth):
    if depth == 0 or rng.random() < .15:
        return ("lit", w, rng.getrandbits(w)) if rng.random() < .3 else ("input", w, w*4 + rng.randrange(3))
    sub = lambda v: random_term(rng, v, depth-1)
    kind = rng.choice(["bin"]*5 + ["inv", "mux", "slice", "zext", "sext"] + ["cat"]*(w > 1) + ["cmp"]*(4 if w == 1 else 0))
    if kind == "bin":
        return ("bin", w, rng.choice(BINARY), sub(w), sub(w))
    if kind == "inv":
        return ("inv", w, sub(w))
    if kind == "mux":
        return ("mux", w, sub(1), sub(w), sub(w))
    if kind == "slice":
        low = rng.randrange(4)
        return ("slice", w, low, sub(w+low+rng.randrange(2)))
    if kind in ("zext", "sext"):
        return (kind, w, sub(rng.randint(1, w)))
    if kind == "cat":
        low = rng.randint(1, w-1)
        return ("cat", w, sub(w-low), sub(low))
    v = rng.randint(1, 8)
    return ("cmp", 1, rng.choice(["eq", "ult", "ule", "slt", "sle"]), sub(v), sub(v))


class Encoder(unittest.TestCase):
    def test_both_encoders_and_the_simulator_agree(self):
        """Python solves with its own clauses, and Lean replays the proof on the clauses that it derives.

        The inputs have fixed values and the goal is the value that the simulator computes."""
        rng, text = random.Random(5), ["import Verilog2Lean.Induct",
                                       "open Verilog2Lean Circuit Refute Induct"]
        for n in range(60):
            t = random_term(rng, rng.randint(1, 9), 3)
            inputs = [(w, w*4+k) for w in range(1, 16) for k in range(3)]
            values = {i: rng.getrandbits(w) for w, i in inputs}
            coder = Coder()
            result = coder.code(t)
            space = dict(HELPERS, **{f"w{i}": v for i, v in values.items()})
            for line in coder.lines:
                exec(line, space)
            value = eval(result, space) + 0
            facts = [("at", 0, ("cmp", 1, "eq", ("input", w, i), ("lit", w, values[i]))) for w, i in inputs]
            goal = ("at", 0, ("cmp", 1, "eq", t, ("lit", t[1], value)))
            clauses, _ = emit(1, [("free", w, 0, i) for w, i in inputs] + [("given", f) for f in facts] + [("goal", goal)])
            model, steps = solve(clauses, proof=True)
            self.assertIsNone(model, t)
            jobs = [f".free {w} 0 {i}" for w, i in inputs] + [f".given (.at 0 {term(f[2])})" for f in facts]
            text += [f"noncomputable def jobs_{n} : List Job := [{', '.join(jobs)}, .goal (.at 0 {term(goal[2])})]",
                     f"def steps_{n} : Steps := {lean_steps(steps, clauses)}",
                     f"theorem agree_{n} : emit 1 jobs_{n} 33 .empty [] [] (fun cs => refutes cs steps_{n}) = true := by decide +kernel"]
        with tempfile.TemporaryDirectory(dir=".") as directory:
            p = lean("\n".join(text) + "\n", directory)
        self.assertEqual(p.returncode, 0, p.stdout[:2000])


    def test_clauses_match_for_each_operation(self):
        """The two encoders give the same clause list, also where constants fold."""
        rng, text = random.Random(9), ["import Verilog2Lean.Induct", "open Verilog2Lean Circuit Refute Induct",
                                       "def flat (cs : List Clause) : List Nat := cs.flatMap fun c => match c with",
                                       "  | .one a => [1, a] | .two a b => [2, a, b] | .tri a b c => [3, a, b, c] | .any as => as.length :: as"]
        for w in (1, 2, 5):
            a, b = ("input", w, 1), ("input", w, 2)
            for second in (b, ("lit", w, rng.getrandbits(w))):
                terms = [("bin", w, op, a, second) for op in BINARY]
                terms += [("cmp", 1, op, a, second) for op in ("eq", "ult", "ule", "slt", "sle")]
                terms += [("cat", 2*w, a, second), ("slice", w, 1, ("cat", 2*w, a, second)), ("inv", w, a),
                          ("zext", w+2, a), ("sext", w+2, a), ("mux", w, ("input", 1, 3), a, second)]
                # A shift of which only some bits are read, as in a memory.
                terms += [("slice", 1, low, ("bin", w, "lshr", a, second)) for low in range(min(w, 3))]
                terms += [("slice", 2, 1, ("bin", 4*w, "lshr", ("cat", 4*w, ("cat", 2*w, a, second), ("cat", 2*w, second, a)), ("zext", 4*w, a)))]
                for t in terms:
                    free = [(w, 1), (w, 2), (1, 3), (t[1], 4)]
                    goal = ("cmp", 1, "eq", t, ("input", t[1], 4))
                    clauses, _ = emit(1, [("free", v, 0, i) for v, i in free] + [("goal", ("at", 0, goal))])
                    numbers = [x for c in clauses for x in (len(c), *c)]
                    jobs = ", ".join(f".free {v} 0 {i}" for v, i in free) + f", .goal (.at 0 {term(goal)})"
                    text.append(f"example : emit 1 [{jobs}] 33 .empty [] [] (fun cs => flat cs == {numbers}) = true := by decide +kernel")
        with tempfile.TemporaryDirectory(dir=".") as directory:
            p = lean("\n".join(text) + "\n", directory)
        self.assertEqual(p.returncode, 0, p.stdout[:2000])


class Behaviour(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=".")
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def circuit(self, text):
        source, out = self.dir/"dut.sv", self.dir/"Dut.lean"
        source.write_text(text)
        translate_auto([source], "dut", {}, [], out)
        return rebuild(out)[0]

    def facts(self, c):
        found = Findings(c)
        self.assertIsNone(found.trouble)
        return found, {f.text for f in found.behaviour.invariant + found.behaviour.relations}

    def test_fifo(self):
        found, facts = self.facts(self.circuit(FIFO))
        for fact in ("count[1:0] = wptr - rptr", "count <= 4", "full <-> count = 4", "dout = mem[rptr]",
                     "rst = 0 and put -> mem'[wptr] = din", "rst = 0 and put = 0 -> mem' = mem",
                     "rst = 0 and put -> wptr' = wptr + 1"):
            self.assertIn(fact, facts)
        text, names, _ = document(found)
        p = lean(text, self.dir)
        self.assertEqual(p.returncode, 0, p.stdout[:2000])
        # The same proofs must fail for a circuit with one changed limit.
        changed = self.circuit(FIFO.replace("full = count == 4", "full = count == 5"))
        self.assertEqual(changed.info["registers"], found.c.info["registers"])
        wrong = text.replace(found.c.emit(), changed.emit())
        self.assertNotEqual(wrong, text)
        p = lean(wrong, self.dir)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("behaviour_step", p.stdout)

    def test_queue_keeps_its_order(self):
        queues = lambda found: [q["text"] for q, _ in found.behaviour.queues]
        found = self.facts(self.circuit(FIFO))[0]
        queue = queues(found)
        self.assertEqual(len(queue), 1)
        self.assertIn("din enters if put, dout leaves if", queue[0])
        self.assertIn("behaviour_queue_0_order", document(found)[1])
        # A buffer of three words in registers, with a flush input and a registered output.
        ring = """module dut(input clk, input rst, input flush, input push, input pop, input [3:0] din,
          output reg [3:0] dout, output full, output empty);
          reg [3:0] a [0:2]; reg [1:0] w, r, n;
          assign full = n == 3; assign empty = n == 0;
          wire put = push && !full, take = pop && !empty;
          always @(posedge clk) begin
            if (put) a[w] <= din;
            if (take) dout <= a[r];
            if (rst || flush) begin w <= 0; r <= 0; n <= 0; end
            else begin
              if (put) w <= w == 2 ? 0 : w + 1;
              if (take) r <= r == 2 ? 0 : r + 1;
              n <= n + put - take;
            end
          end
        endmodule"""
        found = self.facts(self.circuit(ring))[0]
        queue = queues(found)
        self.assertEqual(len(queue), 1)
        self.assertIn("flush = 0", queue[0])
        p = lean(document(found)[0], self.dir)
        self.assertEqual(p.returncode, 0, p.stdout[:2000])
        # Pointers and count still agree, but some word changes, or the wrong one leaves.
        for wrong in (ring.replace("a[w] <= din", "a[w] <= din ^ (w == 1 && r == 1)"), ring.replace("dout <= a[r]", "dout <= a[w]")):
            self.assertNotEqual(wrong, ring)
            self.assertFalse(queues(self.facts(self.circuit(wrong))[0]))

    def test_registers_without_a_clock(self):
        c = self.circuit("""module dut(input clk, input rst, input d, output first, output reg late, output reg [1:0] n);
          (* gclk *) wire g;
          assign first = $initstate;
          always @(posedge g) late <= d;
          always @(posedge clk) n <= rst ? 0 : n == 2 ? 0 : n + 1;
        endmodule""")
        _, facts = self.facts(c)
        self.assertIn("first = 0", facts)
        self.assertTrue([x for x in facts if x.endswith("late' = d")], facts)

    def test_assumptions_are_premises(self):
        source = """module dut(input clk, input rst, input go, output reg [3:0] n);
          always @(posedge clk) if (rst) n <= 0; else if (go) n <= n + 1;
          always @(*) if (n == 5) assume (!go);
          always @(*) assert (n != 9);
        endmodule"""
        found, facts = self.facts(self.circuit(source))
        self.assertIn("n <= 5", facts)
        text, _, rows = document(found)
        self.assertIn("assumptions in the source", rows[0]["premise"])
        self.assertEqual(lean(text, self.dir).returncode, 0)
        _, facts = self.facts(self.circuit(source.replace("assume (!go)", "assume (1)")))
        self.assertNotIn("n <= 5", facts)

    def test_induction_over_several_cycles(self):
        """The assertion only follows from three earlier cycles, because `a` may start anywhere."""
        source = """module dut(input clk, input rst, input d, output [2:0] q);
          reg [2:0] a; reg bad; assign q = a;
          always @(posedge clk) if (rst) begin a <= 0; bad <= 0; end
            else begin a <= (a == 6) ? 0 : (a == 2) ? 0 : a + 1; bad <= (a == 6); end
          always @(*) assert (!bad);
        endmodule"""
        c = self.circuit(source)
        explorer = Findings(c, seconds=30).explorer
        prover = Prover(c)
        asserted = [Fact(("input", 1, i), "never bad") for i, _ in prover.sim.outputs if i > min(prover.outputs)]
        deadline, start = clock() + 30, explorer.starts[0]
        self.assertFalse(prover.deepen([], asserted, start, None, 1, deadline))
        found = prover.deepen([], asserted, start, None, 6, deadline)
        self.assertEqual(found, asserted)
        result = Result(prover, Option(start, None, 1, 1), found, [])
        result.depth = 6
        text = "\n".join(["import Verilog2Lean.Induct", c.emit(), "namespace Generated",
                          "open Verilog2Lean.Induct Verilog2Lean.Refute", *lean_text(result, finish(result))[0], "end Generated", ""])
        self.assertEqual(lean(text, self.dir).returncode, 0)

    def counters(self, count=12):
        """Counters without any connection, so that each has an invariant of its own."""
        rows = [f"if (rst) n{k} <= 0; else if (d[{k}]) n{k} <= n{k} == {k+3} ? 0 : n{k} + 1;" for k in range(count)]
        ports = "".join(f", output reg [7:0] n{k}" for k in range(count))
        return self.circuit(f"module dut(input clk, rst, input [{count-1}:0] d{ports}); always @(posedge clk) begin {' '.join(rows)} end endmodule")

    def test_an_invariant_in_stages(self):
        """Each stage stands without the later ones, and all of them together are the invariant."""
        c = self.counters()
        with patch.object(induct, "STAGE", 3000), patch.object(inductive, "SIZE", 3):
            found = Findings(c, seconds=30)
        self.assertGreater(len(found.behaviour.stages), 2)
        text, names, rows = document(found)
        path = self.dir/"Stages.lean"
        done, extra, whole, log = verify(path, text, names, ENV, 300)
        self.assertTrue(whole, log[-2000:])
        self.assertEqual(path.read_text(), text)
        # Without its last theorems, as when the time is up, the file still holds what the first stage says.
        cut = text.index("def behaviour_part_", text.index("theorem behaviour_stage_1_step "))
        for name, broken in (("time", text[:cut] + "#eval (IO.sleep 1000000 : IO Unit)\n" + text[cut:]),
                             ("error", text[:cut] + "theorem wrong : 1 = 2 := by decide +kernel\n" + text[cut:])):
            with self.subTest(name=name):
                done, _, whole, log = verify(path, broken, names, ENV, 40 if name == "time" else 300)
                self.assertFalse(whole)
                if name == "error":
                    self.assertEqual(done, [])
                    continue
                self.assertIn("behaviour_stage_1_step", done)
                self.assertEqual(lean(path.read_text(), self.dir).returncode, 0)
                every = len(found.behaviour.invariant)
                kept = found.keep(done, rows)
                self.assertTrue(0 < len(found.behaviour.invariant) < every)
                self.assertEqual({r["claim"] for r in kept if r["kind"] == "invariant"} - set(done), set())
                self.assertFalse(found.behaviour.relations)

    def test_a_certificate_with_several_theorems_is_kept_as_a_whole(self):
        c = self.circuit("module dut(input clk, rst, go, output reg [2:0] s); always @(posedge clk) if (rst) s <= 1; else if (go) s <= {s[1:0], s[2]}; endmodule")
        with patch.object(Findings, "known", lambda self, r: False):
            found = Findings(c, seconds=20)
        _, names, rows = document(found)
        exact = [r["claim"] for r in rows if r["claim"] in found.theorems]
        self.assertTrue(exact)
        self.assertTrue(set(exact) <= {r["claim"] for r in found.keep(names, rows)})
        self.assertTrue(found.exact)
        last = max(k for k, n in enumerate(names) if n.startswith(exact[0]))
        self.assertNotIn(exact[0], {r["claim"] for r in found.keep(names[:last], rows)})
        self.assertFalse(found.exact)

    def test_the_order_does_not_depend_on_wire_numbers(self):
        """Two versions of Yosys number the same wires in another order."""
        c, first = self.counters(4), None
        for turn in range(2):
            found = Findings(c, seconds=30)
            grouped = found.behaviour.engine.grouped
            found.behaviour.engine.grouped = lambda facts: grouped(facts)[::-1]
            finish(found.behaviour)
            texts = [f.text for f in found.behaviour.invariant]
            self.assertEqual(texts, sorted(texts, key=lambda x: (len(x), x)))
            first = first or texts
            self.assertEqual(texts, first)

    def test_a_table_with_an_enable(self):
        """Without a reset the register can hold anything until the enable loads it from the table."""
        rows = " ".join(f"{k}: q <= {(k*k*37) % 200};" for k in range(16))
        found, facts = self.facts(self.circuit(
            f"module dut(input clk, en, input [3:0] a, output reg [7:0] q); always @(posedge clk) if (en) case (a) {rows} endcase endmodule"))
        self.assertTrue(found.behaviour.invariant, facts)
        self.assertEqual([v for _, v in found.behaviour.start], [1])
        self.assertEqual(lean(document(found)[0], self.dir).returncode, 0)

    def test_a_missing_reset_gives_no_invariant(self):
        source = "module dut(input clk, input d, output reg [3:0] n); always @(posedge clk) if (d) n <= n + 3; endmodule"
        found, facts = self.facts(self.circuit(source))
        self.assertFalse(found.behaviour.invariant)
        self.assertIn("d = 0 -> n' = n", facts)
        self.assertEqual(lean(document(found)[0], self.dir).returncode, 0)

    def test_a_large_memory_stays_small_for_the_solver(self):
        """Lean's numbering reserves a word of variables for each address bit, billions for this memory."""
        source = """module dut(input clk, input rst, input en, input [15:0] d, output reg [15:0] q);
          reg [15:0] mem [0:4095]; reg [11:0] p;
          always @(posedge clk) begin
            if (rst) p <= 0; else if (en) p <= (p == 2999) ? 0 : p + 1;
            if (en) begin mem[p] <= d; q <= mem[p]; end
          end
        endmodule"""
        c = self.circuit(source)
        prover = Prover(c)
        term_of = prover.next[next(r["id"] for r in c.info["registers"] if r["name"] == "q")]
        clauses, top, _, _ = prover.encode([("q", 0, ("cmp", 1, "eq", term_of, ("lit", 16, 0)))], 1)
        self.assertLess(top, 1 << 20)
        found, facts = self.facts(c)
        self.assertIn("p <= 2999", facts)       # Random runs never come near this value.
        self.assertEqual(lean(document(found)[0], self.dir).returncode, 0)

    def test_shown_words_agree_after_two_cycles(self):
        """Two registers show the last inputs. In one step from any state nothing relates them."""
        source = """module dut(input clk, input rst, input [1:0] g, input [7:0] a, b, output bad);
          reg [7:0] x, y, z; reg [1:0] h; reg on;
          always @(posedge clk) begin
            x <= a; y <= b; z <= g[0] ? a : b; h <= g; on <= !rst;
          end
          assign bad = on && z != (h[0] ? x : y);
          always @(*) assert (!bad);
        endmodule"""
        found, _ = self.facts(self.circuit(source))
        self.assertFalse(found.open)
        self.assertEqual(lean(document(found)[0], self.dir).returncode, 0)


if __name__ == "__main__":
    unittest.main()
