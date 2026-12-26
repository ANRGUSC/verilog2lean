"""Compare the two front ends of one Yosys build by formal equivalence.

read_verilog and slang parse and elaborate SystemVerilog independently. This
command reads the same sources with both, pairs registers and nets by name and
asks Yosys to prove every pair equal by induction. Agreement for all inputs is
evidence against an elaboration bug in either one. Both sides share the later
passes and the solver, so this stays outside the Lean proof."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess

from .expr import Unsupported
from .frontend import Options, executable, ident, shifts
from .replay import rebuild
from .sources import simple
from .tools import paths


def script(files, top, params, defines, incdirs):
    flags = " ".join(["-D" + ident(x) for x in defines] + ["-I" + simple(d) for d in incdirs])
    names = " ".join(simple(f) for f in files)
    chparam = "".join(f" -chparam {ident(k)} {int(v)}" for k, v in sorted(params.items()))
    generic = "".join(f" -G {ident(k)}={int(v)}" for k, v in sorted(params.items()))
    settle = shifts() + "; proc; flatten; memory_map -keepdc; opt_expr -keepdc; opt_clean; async2sync; dffunmap"
    settle = settle.replace("memory_map", "memory_collect; memory_map")
    return "; ".join([
        f"read_verilog -sv -defer {flags} {names}", f"hierarchy -check -top {top}{chparam}", settle,
        "delete t:$print t:$check t:$assert t:$assume t:$cover", f"rename -top {top}", "design -stash first",
        f"read_slang -j 1 --top {top} -D SYNTHESIS=1 -D YOSYS=1 {flags}{generic} {names}",
        f"hierarchy -check -top {top}", settle,
        "delete t:$print t:$check t:$assert t:$assume t:$cover", f"rename -top {top}", "design -stash second",
        f"design -copy-from first -as first {top}", f"design -copy-from second -as second {top}",
        "equiv_make first second paired", "hierarchy -top paired", "opt_expr -keepdc; opt_clean",
        "equiv_simple -undef", "equiv_induct -undef", "equiv_status"])


def crosscheck(files, top, params=None, defines=(), incdirs=(), timeout=120):
    tool = shutil.which(executable(True))
    if not tool:
        raise Unsupported("the cross-check needs a Yosys build with slang")
    text = script(files, top, params or {}, defines, incdirs)
    p = subprocess.run([tool, "-p", paths(tool, text)], capture_output=True, text=True, timeout=timeout, errors="replace")
    if p.returncode:
        stage = "slang" if "read_slang" in p.stdout[-6000:] and "EQUIV_MAKE" not in p.stdout else "yosys"
        return dict(status="not comparable", stage=stage, detail=(p.stderr or p.stdout)[-600:])
    found = re.findall(r"Of those cells (\d+) are proven and (\d+) are unproven", p.stdout)
    if not found:
        return dict(status="not comparable", stage="equiv", detail=p.stdout[-400:])
    proven, open_cells = map(int, found[-1])
    nets = re.findall(r"Unproven \$equiv \S+: (\S+)", p.stdout)
    return dict(status="equivalent" if not open_cells and proven else "empty" if not proven else "unresolved",
                proven=proven, unproven=open_cells, nets=nets[:12])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("model", type=Path, help="a generated .lean model with its sidecar")
    parser.add_argument("--timeout", type=int, default=120)
    args = parser.parse_args()
    try:
        _, meta = rebuild(args.model)
        result = crosscheck([s["path"] for s in meta["sources"]], meta["top"], meta["parameters"],
                            meta["defines"], Options.load(meta).incdirs, args.timeout)
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        parser.exit(1, f"Cross-check failed: {e}\n")
    print(json.dumps(result, indent=2))
    if result["status"] != "equivalent":
        parser.exit(1)


if __name__ == "__main__":
    main()
