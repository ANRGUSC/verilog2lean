"""Models against four-state Icarus on small sources that were once translated wrongly.

The independent fixtures and a spent held-out set found these. Each test is the smallest
source with the same cause."""
import json
import os
from pathlib import Path
from random import Random
import re
import shutil
import tempfile
import unittest

from differential import lockstep
from verilog2lean.automatic import automatic, settle
from verilog2lean.expr import Unsupported
from verilog2lean.frontend import Options, arithmetic, crossings, elaborate, low_selects, named
from verilog2lean.processes import scan
from verilog2lean.syntax import modules, written


class Fidelity(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=".")
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, text, name="dut.sv"):
        path = self.dir/name
        path.write_text(text)
        return path

    def refused(self, path, reason, **options):
        with self.assertRaisesRegex(Unsupported, reason):
            settle([str(path)], "dut", {}, [], Options(**options), 60)

    def agrees(self, text, inputs, outputs, clocked=False, rows=120):
        """The model has a run that shows every bit of Icarus, and no value where Icarus has none."""
        path, rng = self.write(text), Random(3)
        table = [{n: int(k < 3) if n == "rst" else rng.getrandbits(w) for n, w in inputs.items()} for k in range(rows)]
        case = lockstep.Case("dut", inputs, outputs, {"clk": "posedge"} if clocked else {}, table)
        trace = lockstep.icarus([path.resolve()], [case], self.dir)[0]
        c, meta = automatic([str(path)], "dut", {}, [])
        v = lockstep.judge(c, case, trace)
        self.assertEqual((v.status, v.denied, v.fixed), ("agree", [], []))
        self.assertIsNone(lockstep.differs(trace, lockstep.python_run(c, case, v.run)))
        return path, c, meta

    def test_part_of_an_upward_memory_word(self):
        """Yosys wrote d[0:7] into word bits [8:15]. Held-out design RegisterFile."""
        source = """module dut(input clk, rst, a, r, input [0:15] d, output [0:15] o);
          reg [0:15] mem [0:1];
          always @(posedge clk) if (rst) begin mem[0] <= 0; mem[1] <= 0; end else mem[a][0:7] <= d[0:7];
          assign o = mem[r];
        endmodule"""
        path, _, _ = self.agrees(source, dict(rst=1, a=1, r=1, d=16), dict(o=16), True)
        self.refused(path, "from the wrong end")
        # Whole words and downward words stay with Yosys.
        for text in (source.replace("mem[a][0:7] <= d[0:7]", "mem[a] <= d"),
                     source.replace("reg [0:15]", "reg [15:0]").replace("mem[a][0:7]", "mem[a][7:0]")):
            settle([str(self.write(text))], "dut", {}, [], Options(), 60)

    def test_memory_images_of_any_name_are_recorded(self):
        """The image 6805.uc was read but neither listed nor given to the simulators. Held-out designs jt6805*."""
        self.write("a\n5\n3\nc\n", "table.uc")
        path = self.write("""module dut(input [1:0] i, output [3:0] y);
          reg [3:0] rom [0:3]; initial $readmemh("table.uc", rom); assign y = rom[i];
        endmodule""")
        _, meta = settle([str(path)], "dut", {}, [], Options(), 60)
        self.assertEqual([(r["literal"], r["kind"]) for r in meta["dependencies"]], [("table.uc", "data")])

    def test_part_select_that_begins_below_a_memory_word(self):
        """For i < 3 the write was lost. Every chosen part of a memory word goes to slang, loops over constant parts stay."""
        source = """module dut(input clk, rst, a, r, input [2:0] i, input [3:0] v, output [7:0] o);
          reg [8:1] mem [0:1]; integer k;
          always @(posedge clk) if (rst) begin mem[0] <= 0; mem[1] <= 0; end else mem[a][i -: 4] <= v;
          assign o = mem[r];
        endmodule"""
        ports = dict(rst=1, a=1, r=1, i=3, v=4), dict(o=8), True
        for text in (source, source.replace("i -: 4", "i +: 4")):
            path, _, _ = self.agrees(text, *ports)
            self.refused(path, "chosen part of a memory word")
        _, _, meta = self.agrees(source.replace("mem[a][i", "for (k = 0; k < 2; k = k+1) if (v[k]) mem[a][4*k+4"), *ports)
        self.assertEqual(meta["front_end"], "yosys")

    def test_part_of_an_upward_memory_word_in_a_list(self):
        """The first name of the list has no dimension. The search in the text missed the second one."""
        for names in ("reg [0:15] x, mem [0:1];", "`define WORD [0:15]\n reg `WORD mem [0:1];", "typedef logic [0:15] word; word x, mem [0:1];"):
            path, _, _ = self.agrees(f"""module dut(input clk, rst, a, r, input [0:7] d, output [0:15] o);
              {names}
              always @(posedge clk) if (rst) begin mem[0] <= 0; mem[1] <= 0; end else mem[a][0:7] <= d;
              assign o = mem[r];
            endmodule""", dict(rst=1, a=1, r=1, d=8), dict(o=16), True)
            self.refused(path, "from the wrong end")

    def test_chosen_place_inside_a_concatenated_target(self):
        """Yosys lost the write to o."""
        for target in ("{c, o[4*i[0] +: 4]}", "{c, o[i]}", "{o[i], c}"):
            path, _, _ = self.agrees(f"""`define TARGET {target}
            module dut(input clk, rst, input [2:0] i, input [4:0] v, output reg c, output reg [7:0] o);
              always @(posedge clk) if (rst) begin c <= 0; o <= 0; end else `TARGET <= v + c;
            endmodule""", dict(rst=1, i=3, v=5), dict(c=1, o=8), True)
            self.refused(path, "inside a concatenation")

    def test_part_select_that_begins_below_an_upward_vector(self):
        """The same loss in a plain vector that begins at 0, which the check on the netlist did not see."""
        path, _, _ = self.agrees("""module dut(input [7:0] b, input [2:0] i, input [3:0] v, output reg [0:7] o);
          always @* begin o = b; o[i -: 4] = v; end endmodule""", dict(b=8, i=3, v=4), dict(o=8))
        self.refused(path, r"part of a vector \[0:n\]")

    def test_memory_images_named_by_a_parameter_are_recorded(self):
        """The image was read, but the list of dependencies was empty."""
        self.write("a\n5\n3\nc\n", "table.uc")
        source = """module dut #(parameter F = "table.uc") (input [1:0] i, output [3:0] y);
          reg [3:0] rom [0:3]; initial $readmemh(F, rom); assign y = rom[i];
        endmodule"""
        path = self.write(source)
        for slang in (False, True):
            _, meta = settle([str(path)], "dut", {}, [], Options(slang=slang), 60)
            self.assertEqual([(Path(r["path"]).name, r["kind"]) for r in meta["dependencies"]], [("table.uc", "data")])
        # Only Yosys itself tells which file a computed name means.
        path = self.write(source.replace('"table.uc"', '"table"').replace("(F,", '({F, ".uc"},'))
        _, meta = settle([str(path)], "dut", {}, [], Options(), 60)
        self.assertEqual([Path(r["path"]).name for r in meta["dependencies"]], ["table.uc"])

    @unittest.skipUnless(shutil.which(os.environ.get("SV2V", "sv2v")), "sv2v is not installed")
    def test_long_shift_counts_through_sv2v(self):
        """Yosys ran in another directory, did not find the map for shifts and went on without it."""
        path = self.write("module dut(input [7:0] a, output [7:0] y); assign y = a << 40'h1_0000_0001; endmodule")
        module, _ = elaborate([str(path)], "dut", {}, [], options=Options(sv2v=True))
        self.assertEqual(module["ports"]["y"]["bits"], ["0"]*8)

    def test_cast_to_a_signed_type(self):
        source = """module dut(input [7:0] u, input signed [7:0] s, output [15:0] a, b, c, output d);
          typedef logic signed [4:0] low; typedef logic [4:0] plain;
          assign a = byte'(u); assign b = low'(u); assign c = plain'(s); assign d = byte'(u) < 0;
        endmodule"""
        path, _, _ = self.agrees(source, dict(u=8, s=8), dict(a=16, b=16, c=16, d=1))
        self.refused(path, "without its sign")
        sized = self.write("module dut #(parameter W = 5) (input [7:0] u, output [15:0] y); assign y = W'(u); endmodule")
        settle([str(sized)], "dut", {}, [], Options(), 60)

    def test_part_select_that_begins_below_the_vector(self):
        """For i < 3 the bits inside the range are written. Yosys dropped them."""
        for bounds in ("[9:0]", "[11:2]", "[2:11]"):
            path, _, _ = self.agrees(f"""module dut(input [9:0] b, input [3:0] i, v, output reg {bounds} o);
              always @* begin o = b; o[i -: 4] = v; end endmodule""", dict(b=10, i=4, v=4), dict(o=10))
            self.refused(path, "below the vector")
        # Upward selects and constant places stay with Yosys.
        path = self.write("""module dut(input [9:0] b, input [2:0] i, input [3:0] v, output reg [9:0] o, output reg [9:0] p);
          integer k; always @* begin o = b; o[i-1 +: 4] = v; p = b; for (k = 0; k < 2; k = k+1) p[4*k+3 -: 4] = v; end endmodule""")
        settle([str(path)], "dut", {}, [], Options(), 60)

    def test_inout_argument_of_a_task(self):
        path = self.write("""module dut(input [7:0] a, output reg [7:0] y);
          task automatic more(inout reg [7:0] p); p = p + 1; endtask
          always @* begin y = a; more(y); end
        endmodule""")
        with self.assertRaisesRegex(Unsupported, "does not copy an inout argument in"):
            automatic([str(path)], "dut", {}, [])

    def test_memory_bits_are_open_before_the_first_write(self):
        """The slang path fixed bits [15:4] to 0 from the start, as they are only written with 0."""
        self.agrees("""module dut(input clk, rst, a, r, input [3:0] d, output [15:0] o);
          reg [15:0] mem [0:1];
          always_ff @(posedge clk) if (rst) begin mem[0] <= '0; mem[1] <= '0; end else mem[a] <= {12'd0, d};
          assign o = mem[r];
          typedef int number; localparam number N = number'(3);
        endmodule""", dict(rst=1, a=1, r=1, d=4), dict(o=16), True)

    def test_star_misses_what_a_function_reads(self):
        source = """module dut(input [3:0] a, m, output reg [3:0] y);
          function [3:0] f(input [3:0] x); f = x & m; endfunction
          function [3:0] g(input [3:0] x); g = f(x); endfunction
          always @* y = g(a);
        endmodule"""
        self.assertEqual(scan(source, "dut")[1], [("dut", "m")])
        with self.assertRaisesRegex(Unsupported, "not in the sensitivity list: dut.m"):
            elaborate([str(self.write(source))], "dut", {}, [])
        self.assertEqual(scan(re.sub(r"always @\*", "always_comb", source), "dut")[1], [])

    def test_set_beside_reset_is_noted(self):
        path = self.write("""module dut(input clk, rst, set, d, output reg q);
          always @(posedge clk or posedge rst or posedge set) if (rst) q <= 0; else if (set) q <= 1; else q <= d;
        endmodule""")
        _, meta = automatic([str(path)], "dut", {}, [])
        self.assertEqual([(r["reading"], r["name"]) for r in meta["readings"]], [("level_controls", "q")])

    def test_index_past_an_inner_dimension(self):
        """The bit p[0][9] does not exist. Yosys took p[1][1]. No simulator at hand reads this source
        by the standard, so the expected bits are computed here."""
        path, rng = self.write("""module dut(input [15:0] b, input i, input [3:0] j, v, output reg [15:0] o, u, output n);
          reg [1:0][7:0] p, q; wire [1:0][7:0] w = b;
          always @* begin p = b; p[i][j] = v[0]; o = p; q = b; q[i][j +: 4] = v; u = q; end
          assign n = w[i][j];
        endmodule"""), Random(1)
        self.refused(path, "leave its dimension")
        rows = [dict(b=rng.getrandbits(16), i=rng.getrandbits(1), j=rng.getrandbits(4), v=rng.getrandbits(4)) for _ in range(100)]
        trace = []
        for r in rows:
            bits = [f"{r['b']:016b}"[::-1]]*2
            for k, width in enumerate((1, 4)):
                bits[k] = "".join(str(r["v"] >> at-r["j"]-8*r["i"] & 1) if at//8 == r["i"] and 0 <= at-8*r["i"]-r["j"] < width else x
                                  for at, x in enumerate(bits[k]))
            trace += [[bits[0][::-1], bits[1][::-1], str(r["b"] >> 8*r["i"]+r["j"] & 1) if r["j"] < 8 else "x"]]*3
        case = lockstep.Case("dut", dict(b=16, i=1, j=4, v=4), dict(o=16, u=16, n=1), {}, rows)
        c, _ = automatic([str(path)], "dut", {}, [])
        v = lockstep.judge(c, case, trace)
        self.assertEqual((v.status, v.fixed), ("agree", []))
        first = self.write("""module dut(input [15:0] b, input [3:0] j, output n);
          wire [1:0][7:0] w = b; assign n = w[0][j]; endmodule""")
        self.refused(first, "leave its dimension")
        # An index that cannot leave its dimension stays with Yosys.
        narrow = self.write("""module dut(input [15:0] b, input i, input [2:0] j, output n);
          wire [1:0][7:0] w = b; assign n = w[i][j]; endmodule""")
        settle([str(narrow)], "dut", {}, [], Options(), 60)

    def test_both_forms_of_the_netlist_text(self):
        """The two checks above found nothing in the text of Yosys 0.72. These are both forms, shortened, of
        `o[i -: 4] = v; o[i-1] = w[8+j]; n = p[i*2][j];`. Only the first and the last select are wrong."""
        cells = [("add", "1.2-1.10", True, r"\i", "1"), ("sub", "1.2-1.10", True, "@0", "4"), ("sub", "1.1-1.14", True, "{ 1'0 @1 }", "0"),
                 ("sub", "2.3-2.6", False, r"\i", "1"), ("sub", "2.1-2.17", True, "{ 1'0 @3 }", "0"), ("add", "2.13-2.16", False, "8", r"\j"),
                 ("mul", "3.7-3.10", False, r"\i", "2"), ("mul", "3.7-3.10", True, "@6", "8"), ("add", "3.11-3.14", True, "@7", r"\j")]
        def forms(new):
            """The netlist and the tree. Yosys 0.52 gives line 0 to ranges and to the cells that it adds."""
            own = lambda place: place if new else "0.0-0.0"
            tree = [f"  AST_RANGE <dut.sv:{own(x)}>" for x in ("1.2-1.10", "2.2-2.7", "2.12-2.17", "3.6-3.11", "3.11-3.14")]
            tree += [f"  AST_SUB <dut.sv:{own('1.2-1.10')}>", f"  AST_ADD <dut.sv:{own('1.2-1.10')}>"]      # For [i -: 4].
            names, text = [], ""
            for kind, place, added, *pins in cells:
                place = own(place) if added else place
                spot = f"$dut.sv:{place.split('.')[0]}"
                names.append(f"{spot}${kind}${len(names)}" if new else f"${kind}{spot}${len(names)}")
                tree += [] if added else [f"  AST_{kind.upper()} <dut.sv:{place}>"]
                a, b = (re.sub(r"@(\d)", lambda m: names[int(m[1])] + "_Y", x) for x in pins)
                text += (f'  attribute \\src "dut.sv:{place}"\n  cell ${kind} {names[-1]}\n    parameter \\A_WIDTH 4\n    parameter \\B_WIDTH 4\n'
                         f"    connect \\A {a}\n    connect \\B {b}\n    connect \\Y {names[-1]}_Y\n  end\n")
            if new:
                table = 'metadata\n  twines\n    root 1 "j"\n'
                text = text.replace(r"\j", r"$pub@1  # \j")
                for n, name in enumerate(names, 1):
                    table += f'    root {n}0 "{name}"\n    suffix {n}1 {n}0 "_Y"\n'
                    text = text.replace(name + "_Y", f"$priv@{n}1").replace(name, f"$priv@{n}0  # {name}")
                text = table + "  end\nend\n" + text
            return text, modules(["AST_MODULE <dut.sv:1.1-4.10>", *tree])
        def judge(text, tree):
            text = named(text)
            found = arithmetic(text, written(tree))
            return low_selects(text, found), crossings(found, False)
        for new in (False, True):
            text, tree = forms(new)
            self.assertEqual(judge(text, tree), (["dut.sv"], ["dut.sv"]))
            # The checks do not pass over a form that they do not know.
            for old, other in ((r"^  cell ", "  gate "), (r"^  cell (\S+) ", r"  cell \1 as "), (r"1'0", "1'b0"), (r"(\\B) (\d)$", r"\1 32'd\2"),
                               (r"(\\Y) \S+", r"\1 %7"), (r"^    suffix .*\n", ""), (r"dut\.sv:(\d+)\.\S+\"", r'dut.sv:\1"')):
                changed = re.sub(old, other, text, flags=re.M)
                if changed != text:
                    with self.subTest(new=new, form=other), self.assertRaisesRegex(Unsupported, "RTLIL in an unknown form"):
                        judge(changed, tree)

    def test_the_causes_name_fixtures(self):
        here = Path("differential")
        for name in json.loads((here/"causes.json").read_text()):
            self.assertTrue((here/"independent"/f"{name}.sv").exists(), name)


if __name__ == "__main__":
    unittest.main()
