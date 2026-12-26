import argparse
import json
from pathlib import Path
import subprocess
from .automatic import automatic
from .expr import Unsupported
from .frontend import Options, elaborate, digest
from .library import environment
from .lower import Circuit


def save(c, metadata, out):
    text = c.emit()
    kind = ("sampled clock-level" if c.levels else "sampled edge-event" if c.events else "synchronous")
    metadata.update(c.info, lean_sha256=digest(text.encode()),
                    scope=kind+" synthesized two-state netlist", checked_by_generator=False)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text)
    out.with_suffix(".json").write_text(json.dumps(metadata, indent=2)+"\n")
    return c


def translate(files, top, params, defines, nondet, out, *, events=False, ports_only=False,
              features=(), options=None, **legacy):
    m, metadata = elaborate(files, top, params, defines, options=options or Options(**legacy))
    c = Circuit(m, nondet, events=events, ports_only=ports_only, features=features).build()
    return save(c, metadata, out)


def translate_auto(files, top, params, defines, out, *, options=None, timeout=120):
    c, metadata = automatic(files, top, params, defines, options=options, timeout=timeout)
    return save(c, metadata, out)


def main():
    p = argparse.ArgumentParser(description="Translate synthesized RTL into Lean 4")
    p.add_argument("files", nargs="+")
    p.add_argument("--top", required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("-P", "--param", action="append", default=[])
    p.add_argument("-D", "--define", action="append", default=[])
    p.add_argument("-I", "--incdir", action="append", default=[], help="include search directory")
    p.add_argument("--auto", action="store_true",
                   help="add only the options this design needs, and record why each was needed")
    p.add_argument("--events", action="store_true", help="explicit edge inputs and sampled asynchronous resets")
    p.add_argument("--levels", action="store_true", help="sample clock levels, for derived and gated clocks")
    p.add_argument("--latches", action="store_true", help="model level-sensitive latches")
    p.add_argument("--tristate", action="store_true", help="split bidirectional ports into value, input and enable")
    p.add_argument("--assertions", action="store_true", help="expose RTL assertions as one-bit outputs")
    p.add_argument("--opaque", action="store_true", help="let outputs of cells without a body take any value")
    p.add_argument("--expand-memory", action="store_true", help="split each memory into one register per word")
    p.add_argument("--zero-delay", action="store_true", help="ignore # delays and specify blocks")
    p.add_argument("--pragmas", action="store_true", help="honor translate_off regions as synthesis does")
    p.add_argument("--implicit-nets", action="store_true", help="accept undeclared one-bit nets")
    p.add_argument("--late-declarations", action="store_true", help="with --slang, accept a use before its declaration")
    p.add_argument("--edge-order", action="store_true",
                   help="read values from before the edge, also where a blocking assignment leaves the order open")
    p.add_argument("--full-sensitivity", action="store_true", help="complete each sensitivity list, as synthesis does")
    p.add_argument("--undriven", action="store_true", help="let undriven nets take any value (needs --nondet)")
    p.add_argument("--ports-only", action="store_true", help="exclude display-only $print side effects, logged in metadata")
    p.add_argument("--sv2v", action="store_true", help="preprocess SystemVerilog with external sv2v")
    p.add_argument("--slang", action="store_true", help="use the slang front end of YoWASP Yosys")
    p.add_argument("--single-unit", action="store_true", help="with --slang, share macros between source files")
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
        options = Options(sv2v=args.sv2v, slang=args.slang, single_unit=args.single_unit, defer=args.defer,
                          yosys_memory_mib=args.yosys_memory_mib, incdirs=tuple(args.incdir),
                          zero_delay=args.zero_delay, pragmas=args.pragmas,
                          late_declarations=args.late_declarations,
                          implicit_nets=args.implicit_nets, edge_order=args.edge_order,
                          full_sensitivity=args.full_sensitivity, undriven=args.undriven,
                          tristate=args.tristate, expand_memory=args.expand_memory)
        features = [k for k in ("levels", "latches", "tristate", "assertions", "opaque") if getattr(args, k)]
        if args.auto:
            if args.nondet or args.events or args.ports_only or features:
                p.error("--auto chooses the observation model itself")
            c = translate_auto(args.files, args.top, params, args.define, args.out, options=options)
        else:
            c = translate(args.files, args.top, params, args.define, args.nondet, args.out,
                          events=args.events, ports_only=args.ports_only, features=features,
                          options=options)
        print(" ".join(f"{k}={len(c.info[k])}" for k in ("gates","registers","outputs","choices","events","excluded_prints")))
        if args.auto:
            for row in json.loads(args.out.with_suffix(".json").read_text())["relaxations"]:
                print(f"  {row['option']}: {row['reason']}")
        if args.check:
            subprocess.run(["lean","-DwarningAsError=true",str(args.out)],env=environment(),check=True)
    except (ValueError, OSError, subprocess.SubprocessError) as e:
        need = getattr(e, "need", None)
        hint = f"The option --{need.replace('_', '-')} admits this, or --auto finds every option that is needed.\n" if need and not args.auto else ""
        p.exit(1, f"Translation or verification failed: {e}\n{hint}")


if __name__ == "__main__":
    main()
