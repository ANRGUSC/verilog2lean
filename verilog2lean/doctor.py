"""Check the programs that verilog2lean needs, and say what to do about each that is missing."""
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile

from . import library
from .expr import Unsupported
from .frontend import executable
from .refute import solver
from .tools import yosys, yosys_version

INSTALL = "https://github.com/ANRGUSC/verilog2lean/blob/main/docs/install.md"


def first_line(command, **more):
    try:
        p = subprocess.run(command, capture_output=True, text=True, timeout=600, **more)
    except (OSError, subprocess.SubprocessError) as e:
        return None, str(e)
    text = (p.stdout + p.stderr).strip()
    return p.returncode == 0, text.splitlines()[0] if text else ""


def python():
    return sys.version_info >= (3, 11), f"Python {platform.python_version()}", "Install Python 3.11 or later"


def lean():
    wanted = library.toolchain_environment().get("ELAN_TOOLCHAIN") or library.pin(library.sources())
    if not shutil.which("lean"):
        return False, "lean was not found", f"Install elan, then run: elan toolchain install {wanted}"
    ok, said = first_line(["lean", "--version"], env=library.toolchain_environment())
    number = wanted.rsplit(":v", 1)[-1]
    if ok and re.search(rf"version {re.escape(number)}\b", said):
        return True, f"Lean {number}", ""
    return False, f"Lean {number} is needed, and lean says: {said[:200]}", f"Run: elan toolchain install {wanted}"


def lean_library():
    found = library.find()
    todo = "Run `verilog2lean setup`, or `lake build Verilog2Lean` inside a Lake project that requires the library"
    if not found:
        return False, "the Lean library is not compiled", todo
    where = f"{found.place}, {found.root}"
    if found.same_sources() is False:
        return False, f"the Lean library in {where} belongs to another version", (
            f"Install version {library.version()} of the library, or the Python package that belongs to it")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"Try.lean"
        path.write_text("import Verilog2Lean\n#check Verilog2Lean.Circuit.Expr\n")
        ok, said = first_line(["lean", str(path)], env=library.environment())
    return bool(ok), f"Lean library: {where}" if ok else f"Lean cannot load the library of {where}: {said[:300]}", todo


def sat_solver():
    try:
        ok, said = first_line([solver(), "--version"])
    except (OSError, Unsupported) as e:
        ok, said = False, str(e)
    return bool(ok), f"CaDiCaL {said[:80]}" if ok else f"no SAT solver: {said[:200]}", "It comes with Lean. Reinstall the Lean version above"


def verilog():
    todo = "Install Yosys 0.52 or later, or run: pip install yowasp-yosys"
    try:
        tool = yosys()
    except Unsupported as e:
        return False, str(e), todo
    found = yosys_version(tool)
    return (True, f"Yosys {found[0]}.{found[1]} as {tool}", "") if found else (False, f"{tool} does not run", todo)


def slang():
    tool = executable(True)
    ok, said = first_line([tool, "-q", "-p", "help read_slang"]) if shutil.which(tool) else (False, "")
    return bool(ok), f"slang front end in {tool}" if ok else "no slang front end", (
        "Without it more SystemVerilog is refused. Run: pip install yowasp-yosys")


def icarus():
    found = shutil.which("iverilog") and shutil.which("vvp")
    said = first_line(["iverilog", "-V"])[1] if found else ""
    return bool(found), said.split(" (")[0] or "no Icarus Verilog", (
        "Without it a run that breaks an assertion is not replayed on your source. Install iverilog")


CHECKS = [(python, True), (verilog, True), (lean, True), (sat_solver, True), (lean_library, True), (slang, False), (icarus, False)]


def main():
    missing = 0
    for check, needed in CHECKS:
        ok, said, todo = check()
        print(f"{'ok     ' if ok else 'MISSING' if needed else 'without'}  {said}")
        if not ok:
            print(f"         {todo}")
            missing += needed
    print("Everything that is needed is there." if not missing else f"{missing} of the needed parts are missing. See {INSTALL}")
    sys.exit(1 if missing else 0)


if __name__ == "__main__":
    main()
