import argparse
import json
from pathlib import Path
import subprocess
from .frontend import elaborate, digest
from .lower import Circuit, Unsupported


def translate(files, top, params, defines, nondet, out, *, events=False, ports_only=False, sv2v=False, defer=False, yosys_memory_mib=None):
    m, metadata = elaborate(files, top, params, defines, sv2v=sv2v, defer=defer,
                            yosys_memory_mib=yosys_memory_mib)
    c = Circuit(m, nondet, events=events, ports_only=ports_only).build()
    text = c.emit()
    metadata.update(c.info, lean_sha256=digest(text.encode()),
                    scope=("sampled edge-event" if events else "synchronous")+" synthesized two-state netlist",
                    checked_by_generator=False)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text)
    out.with_suffix(".json").write_text(json.dumps(metadata, indent=2)+"\n")
    return c


def main():
    p = argparse.ArgumentParser(description="Translate synthesized RTL into Lean 4")
    p.add_argument("files", nargs="+")
    p.add_argument("--top", required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("-P", "--param", action="append", default=[])
    p.add_argument("-D", "--define", action="append", default=[])
    p.add_argument("--events", action="store_true", help="explicit edge inputs and sampled asynchronous resets")
    p.add_argument("--ports-only", action="store_true", help="exclude display-only $print side effects, logged in metadata")
    p.add_argument("--sv2v", action="store_true", help="preprocess self-contained SV with external sv2v")
    p.add_argument("--defer", action="store_true", help="apply parameter overrides at initial elaboration")
    p.add_argument("--yosys-memory-mib", type=int, help="cap Yosys address space with Linux prlimit")
    p.add_argument("--nondet", action="store_true", help="represent X bits and PMUX conflicts by explicit choices")
    p.add_argument("--check", action="store_true", help="check the emitted model and theorem with Lean")
    args = p.parse_args()
    if args.out.suffix != ".lean":
        p.error("output must have .lean extension")
    try:
        params = {}
        for item in args.param:
            name, v = item.split("=", 1)
            if name in params:
                raise Unsupported("duplicate parameter "+name)
            params[name] = int(v, 0)
        c = translate(args.files, args.top, params, args.define, args.nondet, args.out,
                      events=args.events, ports_only=args.ports_only,
                      sv2v=args.sv2v, defer=args.defer, yosys_memory_mib=args.yosys_memory_mib)
        print(" ".join(f"{k}={len(c.info[k])}" for k in ("gates","registers","outputs","choices","events","excluded_prints")))
        if args.check:
            subprocess.run(["lake","env","lean","-DwarningAsError=true",str(args.out)],check=True)
    except (ValueError, OSError, subprocess.SubprocessError) as e:
        p.exit(1, f"Translation or verification failed: {e}\n")


if __name__ == "__main__":
    main()
