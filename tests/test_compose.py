"""Contracts of stream blocks: what is proved, what is refused, and that Lean looks at the real circuit."""
from pathlib import Path
import re
import tempfile
import unittest

from verilog2lean.breach import document as breach_document, find, replay
from verilog2lean.compose import THEOREMS, build
from verilog2lean.contract import Search, Sources, compile_lean, interface, loose_paths, prove
from verilog2lean.expr import Unsupported

HERE = Path("examples/compose")
SCALE = dict(scale_wires="scale_function", scale_steps="scale_function")
PORTS = """(input logic clk, rst, input logic in_valid, output logic in_ready, input logic [7:0] in_data,
  output logic out_valid, input logic out_ready, output logic [7:0] out_data);"""
# A register slice with a reset that is active low, and names in another style.
SLICE = """module slice (input logic clk_i, rst_ni, input logic valid_i, output logic ready_o, input logic [7:0] data_i,
  output logic valid_o, input logic ready_i, output logic [7:0] data_o, output logic busy);
  logic [7:0] a, b; logic fa, fb;
  assign ready_o = !fa || !fb; assign valid_o = fa || fb; assign data_o = fb ? b : a; assign busy = valid_o;
  wire fill = valid_i && ready_o, move = fa && !fb;
  always_ff @(posedge clk_i) begin
    if (fill) a <= data_i;
    if (move && !ready_i) b <= a;
    if (!rst_ni) begin fa <= 0; fb <= 0; end
    else begin if (fill || move) fa <= fill; if (move ? !ready_i : fb && ready_i) fb <= move; end
  end
endmodule
"""


class Compose(unittest.TestCase):
    SLOT = f"""{PORTS} logic full; logic [7:0] word;
      assign in_ready = !full || out_ready; assign out_valid = full; assign out_data = word;
      always_ff @(posedge clk) begin if (in_ready) word <= in_data; if (rst) full <= 0; else if (in_ready) full <= in_valid; end endmodule
    """
    CHAIN = f"""module dut {PORTS} logic v, r; logic [7:0] d;
      slot one (.clk, .rst, .in_valid, .in_ready, .in_data, .out_valid(v), .out_ready(r), .out_data(d));
      slot two (.clk, .rst, .in_valid(v), .in_ready(r), .in_data(d), .out_valid, .out_ready, .out_data);
    endmodule
    """

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=".")
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, text, name="dut.sv"):
        path = self.dir/name
        path.write_text(text)
        return path

    def search(self, sources, top, params=None):
        params = params or {}
        circuit, meta = sources.circuit(top, params)
        face = interface(circuit.info)
        loose_paths(circuit, face)
        search = Search(circuit, face, [sources.function(top, params, s.width, face.output.width) for s in face.inputs], 40)
        return search, search.run(sources.view(top, params, circuit, face)), meta

    def broken(self, name, *changes):
        """A block of the example with some text replaced."""
        text = (HERE/"blocks.sv").read_text()
        start = text.index(f"module {name} ")
        body = text[start:text.index("endmodule", start)] + "endmodule\n"
        for old, new in changes:
            self.assertIn(old, body)
            body = body.replace(old, new)
        return Sources([self.write(body), HERE/"views.sv"], functions={k: v for k, v in SCALE.items() if k == name})

    def test_faults_have_no_contract(self):
        # Fault, and the kind of breach that a run shows, if a finite run can show it.
        faults = [("fifo_count", [("count != (1 << A)", "1")], "offer"),
                  ("fifo_wrap", [("rd[A] != wr[A] && ", "")], None),            # Never accepts a word.
                  ("slot_skid", [("second ? spare : in_data", "in_data")], "order"),
                  ("slot_skid", [("if (take || !first) main", "main")], "offer"),
                  ("scale_wires", [("* 3 + 1", "* 3 + 2")], "order"),
                  ("scale_steps", [("if (move) two <= one", "two <= one")], "offer"),
                  ("merge_turns", [("locked <= out_valid && !out_ready", "locked <= 0")], None),
                  ("merge_register", [("free && !(a_ready && a_valid)", "free")], "order"),
                  ("merge_register", [("turn <= 1", "turn <= 0")], None)]       # The second source may starve.
        for name, changes, kind in faults:
            with self.subTest(name=name, change=changes[0][1]):
                search, found, meta = self.search(self.broken(name, *changes), name)
                self.assertIsNone(found)
                run = find(search, 4)
                if kind:
                    self.assertEqual(run.kind, kind)
                    self.assertEqual(replay(search, meta, run, self.dir/"bench.sv"), "confirmed")

    def test_lean_checks_a_breach_of_a_merge(self):
        search, found, _ = self.search(self.broken("merge_register", ("free && !(a_ready && a_valid)", "free")), "merge_register")
        path = self.write(breach_document(search, find(search, 5), "Breach"), "Breach.lean")
        compile_lean(path, ["Breach.refuted"])
        # The block itself passes, so the same run is none of its runs.
        good, _, _ = self.search(Sources([HERE/"blocks.sv"]), "merge_register")
        self.assertIsNone(find(good, 2))

    def test_the_level_of_the_reset(self):
        """A name such as rst_in looks active low. The tool says what it assumed, and an option sets it."""
        text = (HERE/"blocks.sv").read_text()
        start = text.index("module slot_half ")
        source = Sources([self.write(re.sub(r"\brst\b", "rst_in", text[start:text.index("endmodule", start)]) + "endmodule\n")])
        found, _, search, _ = prove(source, "slot_half", {}, "Slot", seconds=10)
        self.assertIsNone(found)
        self.assertIn("rst_in, active low by its name", search.face.said)
        found, text, search, _ = prove(source, "slot_half", {}, "Slot", level="high")
        self.assertIn("rst_in, active high", search.face.said)
        compile_lean(self.write(text, "Slot.lean"), ["Slot.contract"])

    def test_a_system_with_a_broken_block_is_refused(self):
        source = Sources([self.write(self.CHAIN + "module slot " + self.SLOT.replace("if (in_ready) word", "if (in_valid) word"))])
        with self.assertRaisesRegex(Unsupported, "slot: NO CONTRACT.*on offer"):
            build(source, "dut", {}, self.dir/"out")
        self.assertFalse((self.dir/"out/Dut.lean").exists())

    def test_a_changed_system_does_not_pass(self):
        """Lean rejects the file of a system if its claim, its circuit or a connection changes."""
        build(Sources([self.write(self.CHAIN + "module slot " + self.SLOT)]), "dut", {}, self.dir/"out")
        path = self.dir/"out/Dut.lean"
        text, names = path.read_text(), [f"Dut.{t}" for t in THEOREMS]
        nets = re.findall(r"^def net\d+ : Net 8 := (.*)$", text, re.M)
        gate = re.search(r"\.inv \(\.input \d+ : Expr 1\)", text)[0]
        changes = [("Meets (stage 2 id)", "Meets (stage 1 id)"), (gate, gate.replace(".inv (", "(")), (nets[1], nets[0])]
        for old, new in changes:
            self.assertIn(old, text)
            path.write_text(text.replace(old, new, 1))
            with self.subTest(change=new), self.assertRaisesRegex(Unsupported, "Lean rejected"):
                compile_lean(path, names)

    def test_a_wrong_view_does_not_pass(self):
        for old, new in (("two ? sum", "one ? sum"), ("steps = !two", "steps = 0"), ("count = one + two", "count = two")):
            text = (HERE/"views.sv").read_text()
            self.assertIn(old, text)
            sources = Sources([HERE/"blocks.sv", self.write(text.replace(old, new))], functions=SCALE)
            with self.subTest(view=new):
                self.assertIsNone(self.search(sources, "scale_steps")[1])

    def test_lean_sees_the_circuit(self):
        """The text of a correct proof fails if the claim or the circuit changes."""
        found, text, _, _ = prove(Sources([HERE/"blocks.sv"]), "slot_half", {}, "Slot")
        compile_lean(self.write(text, "Slot.lean"), ["Slot.contract"])
        for old, new in (("Meets (stage 1 id)", "Meets (stage 0 id)"), ("(.mux (.input 2 : Expr 1) (.lit (0#1) : Expr 1)", "(.mux (.input 2 : Expr 1) (.lit (1#1) : Expr 1)"),
                         ("{ valid := 3, data := 4, ready := ", "{ valid := 5, data := 4, ready := ")):
            self.assertIn(old, text)
            with self.subTest(change=new), self.assertRaises(Unsupported):
                compile_lean(self.write(text.replace(old, new), "Slot.lean"), ["Slot.contract"])

    def test_refusals(self):
        cases = {
            "depends on its ready": f"module dut {PORTS} assign out_valid = in_valid && out_ready; assign in_ready = out_ready; assign out_data = in_data; endmodule",
            "inputs outside the streams": f"module dut {PORTS.replace('rst,', 'rst, stop,')} assign out_valid = in_valid; assign in_ready = out_ready; assign out_data = in_data; endmodule",
            "one or two input streams": f"module dut {PORTS.replace('output logic in_ready', 'output logic in_rdy')} assign out_valid = in_valid; assign in_rdy = out_ready; assign out_data = in_data; endmodule"}
        for reason, text in cases.items():
            with self.subTest(reason=reason), self.assertRaisesRegex(Unsupported, reason):
                self.search(Sources([self.write(text)]), "dut")

    def test_systems_that_are_no_plain_connection(self):
        block = lambda name, *pins: f"slot_half {name}(.clk, .rst, .in_valid({pins[0]}), .in_ready({pins[1]}), .in_data({pins[2]}), .out_valid({pins[3]}), .out_ready({pins[4]}), .out_data({pins[5]}));"
        wires = "logic v, r, q; logic [7:0] d;"
        cases = {
            "logic of its own": wires + block("one", "in_valid", "in_ready", "in_data", "v", "q", "d") + "assign q = r && v;" + block("two", "v", "r", "d", "out_valid", "out_ready", "out_data"),
            "port to port": wires + block("one", "in_valid", "in_ready", "in_data", "v", "out_ready", "d") + block("two", "v", "r", "d", "out_valid", "out_ready", "out_data")}
        for reason, body in cases.items():
            with self.subTest(reason=reason), self.assertRaisesRegex(Unsupported, reason):
                build(Sources([HERE/"blocks.sv", self.write(f"module dut {PORTS} {body} endmodule")]), "dut", {}, self.dir/"out")

    def test_other_shapes(self):
        """A reset that is active low, the same block twice, and a merge with a source of its own."""
        top = """module dut (input logic clk_i, rst_ni, input logic valid_i, output logic ready_o, input logic [7:0] data_i,
          output logic valid_o, input logic ready_i, output logic [7:0] data_o);
          logic v, r, b0, b1; logic [7:0] d;
          slice one (.clk_i, .rst_ni, .valid_i, .ready_o, .data_i, .valid_o(v), .ready_i(r), .data_o(d), .busy(b0));
          slice two (.clk_i, .rst_ni, .valid_i(v), .ready_o(r), .data_i(d), .valid_o, .ready_i, .data_o, .busy(b1));
        endmodule"""
        system = build(Sources([self.write(SLICE + top)]), "dut", {}, self.dir/"twice")
        self.assertEqual(system.caps, [4])
        top = """module dut (input logic clk, rst, input logic a_valid, output logic a_ready, input logic [7:0] a_data,
          input logic b_valid, output logic b_ready, input logic [7:0] b_data, output logic out_valid, input logic out_ready, output logic [7:0] out_data);
          logic v, r; logic [7:0] d;
          slot_half only(.clk, .rst, .in_valid(b_valid), .in_ready(b_ready), .in_data(b_data), .out_valid(v), .out_ready(r), .out_data(d));
          merge_register both(.clk, .rst, .a_valid(v), .a_ready(r), .a_data(d), .b_valid(a_valid), .b_ready(a_ready), .b_data(a_data), .out_valid, .out_ready, .out_data);
        endmodule"""
        system = build(Sources([HERE/"blocks.sv", self.write(top)]), "dut", {}, self.dir/"merge")
        self.assertEqual(system.caps, [2, 1])       # The stream b comes first, and passes the slot.


if __name__ == "__main__":
    unittest.main()
