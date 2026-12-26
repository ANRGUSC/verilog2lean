"""docs/assumptions.md against the code: each refusal that it names, and nothing left out."""
import ast
from pathlib import Path
import re
import tempfile
import unittest

from verilog2lean.expr import Unsupported
from verilog2lean.frontend import ALLOWED, BENIGN, Options, elaborate
from verilog2lean.lower import Circuit, FEATURES

TEXT = Path("docs/assumptions.md").read_text()
CODED = [x.replace("\\|", "|") for x in re.findall(r"``(.+?)``|(?<!`)`([^`\n]+)`", TEXT) for x in x if x]
CLOCKED = "module dut(input clk, rst, d, output reg q); always @(posedge clk%s) %s endmodule"
WIRES = "module dut(input a, b, input [3:0] n, output [3:0] y); %s endmodule"
# A short source for each row of the two tables of refusals: the text of the refusal and the strict options that lead there.
REFUSED = {
    "force and release": (WIRES % "wire w; assign y = w; initial force w = a;", "unsynthesized behavior", {}),
    "fork": (WIRES % "initial fork join_none", "unsynthesized behavior", {}),
    "delays": (WIRES % "assign #1 y = n;", "timing control", {}),
    "translate_off": (WIRES % "// synopsys translate_off\n// synopsys translate_on\nassign y = n;", "translate pragmas", {}),
    "unknown values": (WIRES % "assign y = a ? n : 4'bx;", "Use --nondet", {}),
    "division by zero": (WIRES % "assign y = 9 / n;", "Use --nondet", {}),
    "z in a comparison": (WIRES % "assign y = n === 4'b00z0;", "unresolved or high-impedance bit", dict(nondet=True, options=Options(tristate=True))),
    "power": (WIRES % "assign y = n ** n;", "unsupported binary cell \\$pow", {}),
    "two drivers": (WIRES % "assign y = n; assign y = ~n;", "multiple conflicting drivers", {}),
    "no driver": (WIRES % "wire [3:0] w; assign y = w;", "used but has no driver", {}),
    "implicit net": (WIRES % "assign y = w;", "implicitly declared", {}),
    "bidirectional port": ("module dut(input a, b, inout p, output y); assign p = a ? b : 1'bz; assign y = p; endmodule", "tri-state logic", {}),
    "combinational cycle": (WIRES % "wire u, v; assign u = ~(v & a); assign v = ~(u & b); assign y = u;", "combinational cycle", {}),
    "disable": (WIRES % "integer i; reg r; assign y = r; always @* begin : f for (i = 0; i < 4; i = i+1) if (n[i]) disable f; r = 0; end", "Yosys failed", {}),
    "loop without a fixed count": (WIRES % "reg [3:0] r, t; assign y = r; always @* begin r = 0; t = n; while (t != 0) begin t = t >> 1; r = r+1; end end", "Yosys failed", {}),
    "cell without a body": (WIRES % "vendor u(.i(a), .o(y));", "unsupported cell|is not part of the design", {}),
    "race": ("module dut(input clk, d, output reg q); reg t; always @(posedge clk) t = d; always @(posedge clk) q <= t; endmodule", "simulators may disagree", {}),
    "incomplete list": ("module dut(input a, b, output reg q); always @(a) q = a & b; endmodule", "not in the sensitivity list", {}),
    "asynchronous reset": (CLOCKED % (" or posedge rst", "if (rst) q <= 0; else q <= d;"), "unsupported cell \\$adff", {}),
    "two clocks": ("module dut(input c, k, d, output reg q, r); always @(posedge c) q <= d; always @(posedge k) r <= d; endmodule", "multiple clocks", {}),
    "derived clock": ("module dut(input clk, d, output reg q); reg h; always @(posedge clk) h <= ~h; always @(posedge h) q <= d; endmodule", "derived or non-scalar clock", {}),
    "latch": ("module dut(input g, d, output reg q); always @* if (g) q = d; endmodule", "unsupported cell \\$dlatch", {}),
    "display": (CLOCKED % ("", "begin q <= d; $display(\"%b\", d); end"), "unsupported cell \\$print", {}),
    "assertion": (CLOCKED % ("", "begin q <= d; assert (d); end"), "unsupported cell \\$(assert|check)", {}),
    "large memory": ("module dut(input clk, w, input [20:0] a, input [31:0] d, output [31:0] q); reg [31:0] m [0:2097151]; always @(posedge clk) if (w) m[a] <= d; assign q = m[a]; endmodule",
                     "memory exceeds", dict(nondet=True)),
}


class Assumptions(unittest.TestCase):
    def test_each_refusal(self):
        with tempfile.TemporaryDirectory(dir=".") as td:
            path = Path(td)/"dut.sv"
            for name, (text, reason, how) in REFUSED.items():
                with self.subTest(name):
                    path.write_text(text)
                    with self.assertRaisesRegex(Unsupported, reason):
                        module, _ = elaborate([str(path)], "dut", {}, [], options=how.get("options"))
                        Circuit(module, how.get("nondet", False)).build()
                    self.assertIn(f"*{name}*", TEXT)

    def named(self, text):
        """Is a message, with gaps for its variable parts, in the document?"""
        return any(re.search(text, x) for x in CODED)

    def test_every_refusal_of_the_translator_is_listed(self):
        def words(x):
            if isinstance(x, ast.Constant):
                return re.escape(str(x.value))
            if isinstance(x, ast.JoinedStr):
                return "".join(words(v) if isinstance(v, ast.Constant) else ".*" for v in x.values)
            return words(x.left) + words(x.right) if isinstance(x, ast.BinOp) else ".*"
        for name in ("sources", "frontend", "automatic", "expr", "lower"):
            for node in ast.walk(ast.parse(Path(f"verilog2lean/{name}.py").read_text())):
                if isinstance(node, ast.Call) and getattr(node.func, "id", "") == "Unsupported":
                    self.assertTrue(self.named(words(node.args[0]).split("\\\n")[0]), f"{name}.py:{node.lineno}: {words(node.args[0])}")

    def test_every_option_and_ignored_diagnostic_is_listed(self):
        for name in [*Options.__dataclass_fields__, *FEATURES, "nondet", "events", "ports_only"]:
            self.assertIn("--" + dict(incdirs="incdir").get(name, name).replace("_", "-"), TEXT)
        for pattern in BENIGN + [p for ps in ALLOWED.values() for p in ps]:
            self.assertTrue(self.named(pattern), pattern)


if __name__ == "__main__":
    unittest.main()
