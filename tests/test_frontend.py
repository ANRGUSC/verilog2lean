import json
from pathlib import Path
import tempfile
import unittest
from verilog2lean.__main__ import translate
from verilog2lean.expr import Unsupported
from verilog2lean.lower import Circuit
from verilog2lean.prove import check, discover, contract_object


class Frontend(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=".")
        self.addCleanup(tmp.cleanup)
        self.source = Path(tmp.name)/"source.sv"
        self.out = Path(tmp.name)/"Translated.lean"

    def rtl(self, text, nd=False):
        self.source.write_text("module dut"+text+" endmodule\n")
        return translate([self.source], "dut", {}, [], nd, self.out)

    def test_erased_behavior(self):
        for body in ("assign #1 b = a;", "assign #(1) b = a;", "assign b = #2 a;",
                     "/* synthesis translate_off */ assign b = a; /* synthesis translate_on */",
                     'initial $readmemh("file", mem);', '\x60include "body.v"'):
            with self.subTest(body=body), self.assertRaises(Unsupported):
                self.rtl("(input a, output b);" + body)

    def test_source_notes(self):
        self.rtl("(input a,output b); /* #1 */ (* full_case *) wire p=a; assign b=p;")
        meta = json.loads(self.out.with_suffix(".json").read_text())
        self.assertEqual(meta["source_notes"][0]["occurrences"], {"full_case":1})

    def test_bad_clock_domain(self):
        with self.assertRaisesRegex(Unsupported,"multiple clocks"):
            self.rtl("(input c,d,a,output reg x,y);always @(posedge c) x<=a;always @(posedge d)y<=x;")

    def test_async_not_sync(self):
        with self.assertRaisesRegex(Unsupported, "adff"):
            self.rtl("(input c,d,r,output reg q);always @(posedge c or posedge r) if(r) q<=0;else q<=d;")

    def test_latch(self):
        with self.assertRaisesRegex(Unsupported,"latch"):
            self.rtl("(input a,b,output reg q);always @* if(b) q=a;")

    def test_nd(self):
        text = "(input a,output [2:0] b);assign b={a,2'bxx};"
        with self.assertRaisesRegex(Unsupported,"unknown"):
            self.rtl(text)
        self.assertEqual(self.rtl(text,True).info["choices"][0]["width"],2)

    def test_bad_primitive(self):
        with self.assertRaises(Unsupported):
            self.rtl("(input [7:0] a,b, output [7:0] y);assign y=a/b;")

    def test_signals_and_provenance(self):
        c = self.rtl("(input [3:0] a,output [5:0] b);assign b={a,2'b00};")
        self.assertEqual(discover(c),[dict(kind="low",port="b",bits=2,value=0)])
        m = json.loads(self.out.with_suffix(".json").read_text())
        self.assertEqual(m["sources"][0]["path"],str(self.source))
        self.out.write_text(self.out.read_text()+"\n")
        with self.assertRaisesRegex(Unsupported, "digest mismatch"):
            check(self.out, None, self.out.with_name("New.lean"))

    def test_pack_and_overlap(self):
        c = Circuit({"cells":{}, "netnames":{}})
        c.drive([10,11,12,13],1)
        self.assertEqual(str(c.read([11,12])),"(.slice 1 (.input 1 : Expr 4) : Expr 2)")
        with self.assertRaises(Unsupported):
            c.drive([13],2)
        with self.assertRaises(Unsupported):
            c.read(["z"])

    def test_edge_events(self):
        c = translate(["examples/domains.sv"], "domains", {}, [], False, self.out, events=True)
        self.assertEqual({e["name"] for e in c.info["events"]}, {"a_clk.rising", "b_clk.falling"})
        self.assertEqual({e["id"] for e in c.info["events"]},
                         {r["event"] for r in c.info["registers"]})

    def test_print_mode(self):
        text = '(input a, output b); initial $display("status"); assign b=a;'
        with self.assertRaisesRegex(Unsupported, "print"):
            self.rtl(text)
        c = translate([self.source],"dut",{},[],False,self.out,ports_only=True)
        self.assertEqual(len(c.info["excluded_prints"]),1)

    def test_failed_spec(self):
        self.rtl("(input [3:0] a,output [5:0] b);assign b={a,2'b01};")
        proof = self.out.with_name("Failure.lean")
        with self.assertRaisesRegex(Unsupported,"unresolved"):
            check(self.out,[dict(kind="low",port="b",bits=2,value=0)],proof)
        result = json.loads(proof.with_suffix(".json").read_text())
        self.assertEqual(result["status"], "unresolved")
        self.assertIn("unsolved goals",proof.with_suffix(".log").read_text())

    def test_ambiguous_contract(self):
        self.rtl("(input [3:0] a,output [5:0] b);assign b={a,2'b00};")
        proof = self.out.with_name("Previous.lean")
        report = proof.with_suffix(".json")
        report.write_text('{"status":"checked"}')
        bad = dict(kind="low",port="b",bits=2,value=0,after_reset=True)
        with self.assertRaisesRegex(Unsupported, "unexpected contract"):
            check(self.out,[bad],proof)
        self.assertEqual(json.loads(report.read_text())["status"],"unresolved")
        with self.assertRaisesRegex(Unsupported,"duplicate"):
            json.loads('{"kind":"low","value":1,"value":0}',object_pairs_hook=contract_object)


if __name__ == "__main__":
    unittest.main()
