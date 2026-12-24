"""Regressions for models that once said more than their source."""
from itertools import product
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from verilog2lean.__main__ import translate, translate_auto
from verilog2lean.expr import Unsupported
from verilog2lean.frontend import Options, executable
from verilog2lean.invariants import Findings
from verilog2lean.prove import check


class Soundness(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=".")
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.out = self.dir/"Dut.lean"

    def write(self, text, name="dut.sv"):
        path = self.dir/name
        path.write_text(text)
        return path

    def auto(self, text, **extra):
        return translate_auto([self.write(text)], "dut", {}, [], self.out, **extra)

    def meta(self):
        return json.loads(self.out.with_suffix(".json").read_text())

    def test_unknown_branch_stays_open(self):
        source = self.write("module dut(input s, input [3:0] a, b, output [3:0] y);"
                            "assign y = s ? a ^ b : 4'bx; endmodule")
        with self.assertRaisesRegex(Unsupported, "unknown"):
            translate([source], "dut", {}, [], False, self.out)
        c = translate([source], "dut", {}, [], True, self.out)
        self.assertEqual([x["width"] for x in c.info["choices"]], [4])
        with self.assertRaisesRegex(Unsupported, "unresolved"):
            check(self.out, [dict(kind="equation", port="y", op="xor", args=["a", "b"])], self.dir/"P.lean")

    def verdicts(self, source):
        """Names of the proved, open and false assertions."""
        found = Findings(self.auto(source), seconds=20)
        short = lambda names: {n.rsplit(":", 1)[-1] for n in names}
        return short(found.assertions()), short(found.open), short(r.name for r, _ in found.failures)

    def test_an_initial_assumption_holds_only_at_first(self):
        """It once held in every cycle, which left a design in reset for ever."""
        source = """module dut(input clk, rst, output reg [3:0] n);
          initial n = 0;
          initial assume (rst);
          always @(posedge clk) n <= rst ? 0 : n + 1;
          always @(posedge clk) small: assert (n < 9);
          always @(*) begin : first if ($initstate) begin zero: assert (n == 0); end end
        endmodule"""
        proved, left, failed = self.verdicts(source)
        self.assertEqual((left, failed), (set(), {"small"}))
        self.assertEqual(len(proved), 1)

    def test_a_clocked_assumption_holds_only_at_edges(self):
        source = """module dut(input clk, rst_n, go, output reg [2:0] n);
          always @(posedge clk or negedge rst_n) if (!rst_n) n <= 0; else if (go && n != 5) n <= n + 1;
          always @(posedge clk) assume (!(go && n == 5));
          always @(posedge clk) at_edges: assert (!(go && n == 5));
          always @(*) always_so: assert (!(go && n == 5));
        endmodule"""
        proved, left, failed = self.verdicts(source)
        self.assertEqual((proved, left, failed), ({"at_edges"}, set(), {"always_so"}))

    def test_conflicting_drivers(self):
        for body in ("always @(posedge clk) q <= 0; always @(negedge clk) q <= 1;",
                     "always @(posedge clk) q <= d; always @(posedge clk) q <= !d;"):
            with self.subTest(body=body), self.assertRaisesRegex(Unsupported, "conflicting"):
                self.auto("module dut(input clk, d, output reg q); initial q = 0; " + body + " endmodule")
        with self.assertRaisesRegex(Unsupported, "conflicting"):
            self.auto("module dut(input a, b, output y); assign y = a; assign y = b; endmodule")

    def test_all_ones_in_a_constant(self):
        """Yosys 0.52 takes '1 for 1 in parameters and enumerations."""
        source = """module sub #(parameter logic [7:0] a = '1)(output [7:0] y); assign y = a; endmodule
        module dut(output [7:0] p, q, r); localparam logic [7:0] ones = '1;
          typedef enum logic [7:0] {none = 0, all = '1} e; assign p = ones, q = all; sub s(.y(r)); endmodule"""
        c = self.auto(source)
        self.assertEqual({e.tree for _, e in c.bindings["outputs"]}, {("lit", 8, 255)})
        # Anywhere else the parser is right, and stays in use.
        self.auto("module dut(input [7:0] a, output [7:0] y); assign y = a ^ '1; endmodule")
        self.assertEqual(self.meta()["front_end"], "yosys")

    def test_real_arithmetic_avoids_yosys(self):
        """Yosys takes 8'hff for -1 next to a real number, and an MSB of a wide scale factor as a sign."""
        source = "module dut(output [15:0] y); localparam [15:0] p = 0.5 * 8'hf0; assign y = p; endmodule"
        with self.assertRaisesRegex(Unsupported, "real numbers"):
            translate([self.write(source)], "dut", {}, [], False, self.out)
        # Delays and modules out of use do not matter.
        translate([self.write("`timescale 1.0ns/1ps\nmodule dut(input a, output y); assign y = a; endmodule\n"
                              "module other(output [7:0] y); assign y = 2.5; endmodule")], "dut", {}, [], False, self.out)
        if shutil.which(executable(True)):
            c = self.auto(source)
            self.assertEqual(self.meta()["front_end"], "slang")
            self.assertIn(("lit", 16, 120), [e.tree for _, e in c.bindings["outputs"]])

    def test_latch_beside_registers_sees_time_between_edges(self):
        """The latch is open after the edge that clears the state, and before new inputs arrive."""
        self.auto("module dut(input clk, d, input [3:0] a, output reg [3:0] q); reg s; always @(posedge clk) s <= d;"
                  "always @* if (s) q = a; endmodule")
        self.assertTrue(self.meta()["event_mode"])
        with self.assertRaisesRegex(Unsupported, "between clock edges"):
            translate([self.dir/"dut.sv"], "dut", {}, [], False, self.out, features=["latches"])

    def test_first_sample_is_not_the_constant(self):
        c = self.auto("module dut(input clk, output reg q); always @(posedge clk) q <= 1; endmodule")
        self.assertEqual(len(c.info["registers"]), 1)

    def test_unreachable_unknowns_need_no_choice(self):
        # The default of a full case, and data of a disabled write.
        c = self.auto("module dut(input clk, we, input [1:0] k, a, input [3:0] d, output reg [3:0] y, output [3:0] z);"
                      "reg [3:0] m [0:3]; always @(posedge clk) if (we) m[a] <= d; assign z = m[k];"
                      "always @* case (k) 0: y = d; 1: y = ~d; 2: y = 0; 3: y = 5; default: y = 4'bx; endcase endmodule")
        self.assertEqual(c.info["choices"], [])

    def test_first_match_wins_under_case_hints(self):
        """A simulator ignores the hints. So must the model."""
        from verilog2lean.sweep import Sweep
        body = ("module dut(input a, b, output reg x, y); always @* begin x = 0; y = 0; "
                "%s case (1'b1) %s a: y = 1; b: x = 1; default: ; endcase end endmodule")
        hints = (("unique", ""), ("", "// synopsys full_case parallel_case\n"),
                 ("(* full_case, parallel_case *)", ""), ("priority", ""))
        ends = [Options()] + ([Options(slang=True)] if shutil.which(executable(True)) else [])
        for (keyword, comment), options in product(hints, ends):
            with self.subTest(keyword=keyword, comment=comment, slang=options.slang):
                c = self.auto(body % (keyword, comment), options=options)
                self.assertEqual(c.info["choices"], [])
                s = Sweep([])
                for r in c.info["inputs"]:
                    s.table[r["id"]] = [1]
                for i, e in c.bindings["gates"]:
                    s.table[i] = s.eval(e.tree)
                values = {r["name"]: s.eval(e.tree) for r, (_, e) in zip(c.info["outputs"], c.bindings["outputs"])}
                self.assertEqual(values, dict(x=[0], y=[1]))

    def test_struct_member_is_not_an_implicit_net(self):
        text = ("module dut(input logic [7:0] a, output logic [7:0] y); typedef struct packed {logic [7:0] v;} t;"
                "t [0:0] q; assign q[0] = a; assign y = q[0].v; endmodule")
        source = self.write(text)
        with self.assertRaisesRegex(Unsupported, "invent a net"):
            translate([source], "dut", {}, [], True, self.out, options=Options(implicit_nets=True, undriven=True))
        if shutil.which(executable(True)):
            c = self.auto(text)
            self.assertEqual((self.meta()["front_end"], c.info["choices"]), ("slang", []))
        self.auto("module dut(input a, output y); assign w = a; assign y = w; endmodule")
        self.assertIn("implicit_nets", [r["option"] for r in self.meta()["relaxations"]])

    def test_only_compiled_text_is_judged(self):
        body = "module dut(input a, output y); %s assign y = a; endmodule"
        off = "`ifndef SYNTHESIS\ninitial force y = 0;\n`else\n`endif\n"
        on = "`ifdef SYNTHESIS\ninitial force y = 0;\n`endif\n"
        self.auto(body % off)
        with self.assertRaisesRegex(Unsupported, "unsynthesized"):
            self.auto(body % on)
        with self.assertRaisesRegex(Unsupported, "unsynthesized"):
            self.auto("`define SIM\n" + body % off.replace("ifndef SYNTHESIS", "ifdef SIM"))

    def test_word_loops_are_not_bit_loops(self):
        c = self.auto("module dut(input [4:0] g, output [4:0] b); assign b = g ^ (b >> 1); endmodule")
        self.assertEqual(len(c.info["gates"]), 5)
        with self.assertRaisesRegex(Unsupported, "cycle"):
            self.auto("module dut(input [4:0] g, output [4:0] b); assign b = g ^ {b[3:0], b[4]}; endmodule")

    def test_write_collisions_between_processes_stay_open(self):
        head = "module dut(input clk, w, v, input [1:0] a, b, input [3:0] d, e, output [3:0] y); reg [3:0] m [0:3]; assign y = m[a];"
        one = "always @(posedge clk) begin if (w) m[a] <= d; if (v) m[b] <= e; end endmodule"
        two = "always @(posedge clk) if (w) m[a] <= d; always @(posedge clk) if (v) m[b] <= e; endmodule"
        apart = "always @(posedge clk) if (w) m[a] <= d; always @(posedge clk) if (!w) m[b] <= e; endmodule"
        reasons = lambda text: [x["reason"] for x in self.auto(head + text).info["choices"]]
        self.assertEqual(reasons(one), [])
        self.assertEqual(reasons(two), ["simultaneous writes from two processes"])
        self.assertEqual(reasons(apart), [])

    def test_demultiplexer(self):
        from verilog2lean.lower import Circuit
        pins = dict(A=[2, 3], S=[4], Y=[5, 6, 7, 8])
        cell = dict(type="$demux", parameters={}, attributes={}, connections=pins,
                    port_directions=dict(A="input", S="input", Y="output"))
        ports = dict(a=dict(direction="input", bits=[2, 3]), s=dict(direction="input", bits=[4]),
                     y=dict(direction="output", bits=[5, 6, 7, 8]))
        c = Circuit(dict(cells=dict(d=cell), netnames={}, ports=ports)).build()
        self.assertIn(".bin .shl", str(c.bindings["gates"][0][1]))

    def test_simulation_order_needs_an_explicit_reading(self):
        text = ("module dut(input clk, input d, output reg r); reg q; always @(posedge clk) q %s d;"
                "always @(posedge clk) r <= q; endmodule")
        source = self.write(text % "=")
        with self.assertRaisesRegex(Unsupported, "blocking assignment on an edge"):
            translate([source], "dut", {}, [], False, self.out)
        self.auto(text % "=")
        self.assertEqual([(r["reading"], r["name"]) for r in self.meta()["readings"]], [("edge_order", "q")])
        self.auto(text % "<=")
        self.assertEqual(self.meta()["readings"], [])

    def test_incomplete_sensitivity_needs_an_explicit_reading(self):
        text = ("module dut(input a, b, input [1:0] s, output reg y); parameter K = 1; reg t; integer i;"
                "always @(%s) begin t = a; y = 0; for (i = 0; i < 2; i = i+1) if (s == i) y = t & b & K; end endmodule")
        self.auto(text % "a or b")
        self.assertEqual([r["name"] for r in self.meta()["readings"]], ["s"])
        for complete in ("a or b or s", "a, b, s", "*"):
            self.auto(text % complete)
            self.assertEqual(self.meta()["readings"], [])

    def test_delays_need_an_explicit_reading(self):
        self.auto("module dut(input clk, d, output reg q); always @(posedge clk) q <= #1 d; endmodule")
        self.assertIn("zero_delay", [r["option"] for r in self.meta()["relaxations"]])

    def test_includes_and_images_are_hashed(self):
        self.write("`define WIDTH 8\n", "defs.vh")
        self.write("11\n22\n33\n44\n", "rom.hex")
        text = ('`include "defs.vh"\nmodule dut(input [1:0] a, output [`WIDTH-1:0] y);'
                'reg [7:0] rom [0:3]; initial $readmemh("rom.hex", rom); assign y = rom[a]; endmodule')
        c = self.auto(text)
        self.assertEqual(c.info["choices"], [])
        self.assertEqual({d["kind"] for d in self.meta()["dependencies"]}, {"include", "data"})
        (self.dir/"rom.hex").write_text("00\n00\n00\n00\n")
        from verilog2lean.replay import rebuild
        with self.assertRaisesRegex(Unsupported, "drift"):
            rebuild(self.out)

    def test_memory_collision_needs_no_word_registers(self):
        c = self.auto("module dut(input clk, input [9:0] a, b, input [31:0] d, output reg [31:0] q);"
                      "reg [31:0] m [0:1023]; always @(posedge clk) begin m[a] <= d; q <= m[b]; end endmodule")
        self.assertEqual(sorted(r["width"] for r in c.info["registers"]), [32, 32768])
        self.assertLess(len(c.info["gates"]), 6)


if __name__ == "__main__":
    unittest.main()
