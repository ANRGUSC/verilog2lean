"""How the commands find Yosys and the compiled Lean library, also away from the repository."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from verilog2lean import cli, library, tools
from verilog2lean.automatic import automatic
from verilog2lean.expr import Unsupported
from verilog2lean.frontend import elaborate

ROOT = Path(__file__).resolve().parents[1]
YOWASP = shutil.which(os.environ.get("YOSYS_SLANG", "yowasp-yosys"))


def fake(root, toolchain=None, name="Verilog2Lean", text="-- library\n"):
    """A directory that looks like the compiled library."""
    path = root/library.COMPILED
    path.mkdir(parents=True)
    (path/f"{name}.olean").write_text("")
    (root/f"{name}.lean").write_text(text)
    if toolchain:
        (root/"lean-toolchain").write_text(toolchain + "\n")
    return root


class FindLibrary(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        self.tmp = Path(tmp.name).resolve()
        for name in ("VERILOG2LEAN_LIBRARY", "ELAN_TOOLCHAIN"):
            if name in os.environ:
                self.addCleanup(os.environ.__setitem__, name, os.environ.pop(name))
        os.chdir(self.tmp)
        # As if the package were installed, without a checkout around it.
        self.package = self.tmp/"package"
        (self.package/"Verilog2Lean").mkdir(parents=True)
        for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json", "Verilog2Lean.lean"):
            shutil.copy(ROOT/name, self.package/name)
        for p in [patch.object(library, "sources", lambda: self.package),
                  patch.dict(os.environ, VERILOG2LEAN_CACHE=str(self.tmp/"cache"))]:
            p.start()
            self.addCleanup(p.stop)

    def test_nothing_compiled(self):
        self.assertIsNone(library.find())
        with self.assertRaisesRegex(Unsupported, "verilog2lean setup"):
            library.environment()

    def test_a_project_that_requires_the_library(self):
        project = self.tmp/"project"
        fake(project/".lake/packages/verilog2lean", "leanprover/lean4:v0.0.1")
        (project/"lakefile.toml").write_text('name = "mine"\n')
        (project/"lean-toolchain").write_text("leanprover/lean4:v9.9.9\n")
        (project/"lake-manifest.json").write_text(json.dumps(dict(
            packagesDir=".lake/packages", packages=[dict(type="git", name="verilog2lean", url="x")])))
        (project/"rtl").mkdir()
        os.chdir(project/"rtl")
        env = library.environment()
        self.assertEqual(env["LEAN_PATH"], str(project/".lake/packages/verilog2lean"/library.COMPILED))
        # The project's Lean built the library, not the one that the library names.
        self.assertEqual(env["ELAN_TOOLCHAIN"], "leanprover/lean4:v9.9.9")

    def test_a_project_with_a_local_copy(self):
        fake(self.tmp/"copy")
        project = self.tmp/"project"
        project.mkdir()
        (project/"lakefile.lean").write_text("")
        (project/"lake-manifest.json").write_text(json.dumps(dict(packages=[dict(type="path", name="verilog2lean", dir="../copy")])))
        os.chdir(project)
        self.assertEqual(library.find().path.resolve(), self.tmp/"copy"/library.COMPILED)

    def test_the_cache_and_its_lean_version(self):
        fake(library.cache(), "leanprover/lean4:v1.2.3")
        self.assertEqual(library.find().path, library.cache()/library.COMPILED)
        self.assertEqual(library.environment()["ELAN_TOOLCHAIN"], "leanprover/lean4:v1.2.3")

    def test_changed_sources_need_another_cache(self):
        before = library.cache()
        library.fingerprint.cache_clear()
        (self.package/"Verilog2Lean"/"New.lean").write_text("-- new\n")
        self.assertNotEqual(before, library.cache())
        library.fingerprint.cache_clear()

    def test_another_version_is_reported(self):
        fake(self.tmp/"other", text="-- not the same library\n")
        with patch.dict(os.environ, VERILOG2LEAN_LIBRARY=str(self.tmp/"other")):
            self.assertIs(library.find().same_sources(), False)
        with patch.dict(os.environ, VERILOG2LEAN_LIBRARY=str(self.tmp/"nowhere")):
            self.assertIsNone(library.find())


class Places(unittest.TestCase):
    def test_no_module_names_the_library_itself(self):
        """A fixed path works in the repository only."""
        for path in (ROOT/"verilog2lean").glob("*.py"):
            if path.name != "library.py":
                self.assertNotIn(".lake/build", path.read_text(), path.name)

    def test_every_command_exists(self):
        for name, (module, _) in cli.COMMANDS.items():
            self.assertIn("def main(", (ROOT/"verilog2lean"/f"{module}.py").read_text(), name)
        p = subprocess.run([sys.executable, "-m", "verilog2lean.cli", "prove", "--help"], cwd=ROOT, capture_output=True, text=True)
        self.assertIn("usage: verilog2lean prove", p.stdout)


class ChooseYosys(unittest.TestCase):
    def choose(self, named=None, **versions):
        table = {name.replace("_", "-"): v for name, v in versions.items()}
        with (patch.object(tools, "yosys_version", table.get), patch.object(tools.shutil, "which", lambda x: x if x in table else None),
              patch.dict(os.environ, {"YOSYS": named} if named else {})):
            if not named:
                os.environ.pop("YOSYS", None)
            return tools.yosys()

    def test_an_old_one_is_passed_over(self):
        self.assertEqual(self.choose(yosys=(0, 52), yowasp_yosys=(0, 72)), "yosys")
        self.assertEqual(self.choose(yosys=(0, 33), yowasp_yosys=(0, 72)), "yowasp-yosys")
        self.assertEqual(self.choose(yowasp_yosys=(0, 72)), "yowasp-yosys")
        self.assertEqual(self.choose(yosys=(1, 0)), "yosys")

    def test_an_old_one_is_refused(self):
        with self.assertRaisesRegex(Unsupported, "0.33"):
            self.choose(yosys=(0, 33))
        # Who names a tool gets that tool or an error, and never another one.
        with self.assertRaisesRegex(Unsupported, "0.33"):
            self.choose(named="yosys", yosys=(0, 33), yowasp_yosys=(0, 72))

    @unittest.skipUnless(YOWASP, "needs YoWASP Yosys")
    def test_yowasp_below_tmp(self):
        """YoWASP hides /tmp. Work there failed, or went to another front end without a word."""
        self.addCleanup(os.chdir, os.getcwd())
        with TemporaryDirectory(dir="/tmp") as tmp, patch.dict(os.environ, YOSYS=YOWASP):
            shutil.copy(ROOT/"examples/arbiter.sv", tmp)
            found = []
            for place, name in ((ROOT, f"{tmp}/arbiter.sv"), (tmp, "arbiter.sv"), (tmp, f"{tmp}/arbiter.sv"), ("/tmp", f"{Path(tmp).name}/arbiter.sv")):
                os.chdir(place)
                module, _ = elaborate([name], "arbiter", {}, [])
                found.append({m for cell in module["cells"].values() for m in re.findall(r"[^|]*arbiter\.sv", cell["attributes"].get("src", ""))})
                self.assertEqual(found[-1], {name})

    @unittest.skipUnless(YOWASP, "needs YoWASP Yosys")
    def test_newer_yosys_reads_latches_and_shared_nets(self):
        """Yosys 0.72 warns about each latch and stops at a second tri-state driver."""
        with TemporaryDirectory() as tmp, patch.dict(os.environ, YOSYS=YOWASP, YOSYS_SLANG="none", SV2V="none"):
            path = Path(tmp)/"both.sv"
            path.write_text("module both(input en, d, a, b, output reg q, inout w);\nalways @* if (en) q = d;\n"
                            "assign w = a ? d : 1'bz; assign w = b ? d : 1'bz;\nendmodule\n")
            _, meta = automatic([str(path)], "both", {}, [])
        self.assertLessEqual({"latches", "tristate"}, {r["option"] for r in meta["relaxations"]})


if __name__ == "__main__":
    unittest.main()
