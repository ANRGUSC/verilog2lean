import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from .__main__ import Unsupported, audit, generics, identifier, preflight, synthesize
from .canonical import parse_term


class Frontend(unittest.TestCase):
    def test_conservative_rejections(self):
        for source in [
                b"process begin wait for 1 ns; end process;", b"b <= a after 2 ns;",
                b"-- pragma translate_off", b"--PSL assert never foo",
                b"library vendor;", b"assert true;", b"attribute foreign of x;",
                b"file f : text;", b"report \"hi\";", b"b <= 'X';", b'y <= "00XZ";',
                b"y <= (others => '-');", b"p : inout std_logic",
                b"/* hide */", b'c <= "00--"; assert ok;', b"use std.textio.all;"]:
            with self.subTest(source=source), self.assertRaises(Unsupported):
                preflight(source)

    def test_generic_validation(self):
        self.assertEqual(generics(["WIDTH=8", "fast=True"]), {"width": "8", "fast": "true"})
        for invalid in [["a=1", "A=2"], ["=9"], ["a=1;"], ["a=-gfoo"]]:
            with self.assertRaises(Unsupported):
                generics(invalid)
        for name in ["", "abc;", "-opt", "a__b", "x_", "1x"]:
            with self.assertRaises(Unsupported):
                identifier(name)

    def test_ast(self):
        self.assertEqual(parse_term("((a + b) xor (a - b))"),
                         "(.bin .bitXor (.bin .add .a .b) (.bin .sub .a .b))")
        for invalid in ["(a * b)", "a + b", "(c xor d)", "(a + b", "a a"]:
            with self.assertRaises(Unsupported):
                parse_term(invalid)

    def test_dependency_audit(self):
        clean = "'Generated.test' depends on axioms: [propext]\n"
        self.assertEqual(audit(clean, ["Generated.test"]), ["propext"])
        for log in ["", clean * 2, clean.replace("propext", "Unexpected")]:
            with self.assertRaises(Unsupported):
                audit(log, ["Generated.test"])

    def test_ghdl_rejects_malformed(self):
        with self.assertRaisesRegex(Unsupported, "GHDL failed"):
            synthesize([b"entity oops is !!"], "oops", {}, 10)

    def test_failed_attempt_no_fallback_or_stale_success(self):
        with TemporaryDirectory(dir="vhdl") as directory:
            src = Path(directory) / "bad.vhd"
            out = Path(directory) / "run"
            # A valid synthesizable adder, outside the canonical grammar.
            src.write_bytes(Path("vhdl/examples/addword.vhd").read_bytes())
            command = [sys.executable, "-m", "vhdl", str(src), "--top", "addword",
                       "--mode", "canonical", "--out", str(out)]
            r = subprocess.run(command, capture_output=True)
            self.assertNotEqual(r.returncode, 0)
            self.assertIn(b"canonical source", r.stderr)
            self.assertEqual(json.loads((out / "report.json").read_text())["status"], "unresolved")
            self.assertIn(b"fresh output", subprocess.run(command, capture_output=True).stderr)


if __name__ == "__main__":
    unittest.main()
