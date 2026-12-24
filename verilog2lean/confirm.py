"""Replay a failing run on the original source in an independent simulator.

  python3 -m verilog2lean.confirm build/Top.lean build/TopProof.json

Lean checks that an assertion fails in the model of the design. This step checks
the same run without the model: it writes a test bench with the inputs of the
run and simulates the source with Icarus Verilog. A run is confirmed if the
simulator shows the failure in the same sample, and all assumptions of the source
hold until then. Registers whose values differ from the run are listed."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from .expr import Unsupported
from .sva import blank, convert

DONE = "end of the run"


def number(v, w):
    return f"{w}'h{int(v, 0) if type(v) is str else v:x}"


def clocks(info):
    """The clock with its edge, and the name of its event if the model has events."""
    if info.get("clock"):
        return info["clock"]["name"], info["clock"]["edge"], None
    events = info.get("events") or []
    if len(events) != 1:
        raise Unsupported("a run with several clocks or asynchronous resets")
    return events[0]["clock"]["name"], events[0]["clock"]["edge"], events[0]["name"]


def plain(text, number):
    """The assertions and assumptions of a file as calls of a function of the test bench."""
    clean = blank(text)
    for m in reversed(list(re.finditer(r"(?:\b[A-Za-z_]\w*\s*:\s*)?\b(assert|assume)\s*(?:final\b|#\s*0)?\s*(?=\()", clean))):
        depth, end = 0, m.end()
        for end in range(m.end(), len(clean)):
            depth += {"(": 1, ")": -1}.get(clean[end], 0)
            if not depth:
                break
        line = clean.count("\n", 0, m.end()) + 1
        after = " ;" if re.match(r"\s*else\b", clean[end+1:]) else ""
        text = (text[:m.start()] + "\n"*clean.count("\n", m.start(), m.end()) +
                f"if (verilog2lean_replay.check({number}, {'-' if m[1] == 'assume' else ''}{line}, {text[m.end():end+1]})){after}" + text[end+1:])
    return text


def testbench(info, top, params, trace, skipped=()):
    """Verilog text for one run, and the registers that it names, by line."""
    clock, edge, event = clocks(info)
    rest, active = (0, 1) if edge == "rising" else (1, 0)
    simple = lambda n: re.fullmatch(r"[A-Za-z_][\w.\[\]:]*", n) is not None
    inputs = [r for r in info["inputs"]]
    if not all(re.fullmatch(r"[A-Za-z_]\w*", r["name"]) for r in inputs):
        raise Unsupported("a port name that needs an escape")
    registers = [r for r in info["registers"] if simple(r["name"]) and r["name"] not in skipped]
    out, lines = [f"// Run on which {trace['assertion']} fails in sample {trace['failing_sample']}.",
                  "module verilog2lean_replay;"], {}
    out += [f"  reg [{r['width']-1}:0] {r['name']};" for r in inputs]
    values = "".join(f".{k}({v})" + ", " for k, v in params.items()).rstrip(", ")
    out.append(f"  {top} {f'#({values}) ' if values else ''}replayed ({', '.join('.{0}({0})'.format(r['name']) for r in inputs)});")
    out += ["  function check(input integer file, input integer line, input held);",
            "    begin", "      if (held !== 1) $display(\"FAILS %0d:%0d %b\", file, line, held);", "      check = held === 1;", "    end",
            "  endfunction"]
    out += ["  initial begin", f"    {clock} = {rest};"]
    for t, sample in enumerate(trace["samples"]):
        out.append(f"    // Sample {t}")
        if t == 0:
            # The state comes before the inputs, so that an active asynchronous reset acts on it.
            out.append("    #1;")
            for r in registers:
                lines[len(out)+1] = r["name"]
                out.append(f"    replayed.{r['name']} = {number(sample['registers'][r['name']], r['width'])};")
            out.append("    #1;")
        out += [f"    {r['name']} = {number(sample['inputs'][r['name']], r['width'])};" for r in inputs if r["name"] != clock]
        out.append("    #4;")
        if t:
            for r in registers:
                lines[len(out)+1] = r["name"]
                out.append(f"    if (replayed.{r['name']} !== {number(sample['registers'][r['name']], r['width'])}) "
                           f"$display(\"DIFFERS {t} {r['name']} %h\", replayed.{r['name']});")
        out.append(f"    $display(\"SAMPLE {t}\");")
        if event is None or sample["inputs"][event]:
            out.append(f"    {clock} = {active}; #5; {clock} = {rest};")
        else:
            out.append("    #5;")
        out.append("    #1;")
    out += [f"    $display(\"{DONE}\"); $finish;", "  end", "endmodule", ""]
    return "\n".join(out), lines


def confirm(info, files, top, params, defines, incdirs, trace, bench=None, timeout=60):
    """What the simulator says: status, and the registers that it could not compare."""
    tool, play = shutil.which("iverilog"), shutil.which("vvp")
    if not tool or not play:
        return dict(status="no simulator")
    try:
        with TemporaryDirectory() as tmp:
            tmp, sources = Path(tmp), []
            for n, f in enumerate(files):
                # The simulator has no concurrent assertions, and no assumptions. The lines stay the same.
                text = Path(f).read_text(errors="surrogateescape")
                new = plain(convert(text)[0], n)
                if new != text:
                    copy = tmp/f"s{n}"/Path(f).name
                    copy.parent.mkdir()
                    copy.write_text(new, errors="surrogateescape")
                    f = copy
                sources.append(str(f))
            path, skipped = Path(bench) if bench else tmp/"replay.sv", set()
            places = [*incdirs, *sorted({str(Path(f).parent) for f in files})]
            for _ in range(8):
                text, lines = testbench(info, top, params, trace, skipped)
                path.write_text(text)
                p = subprocess.run([tool, "-g2012", "-DSYNTHESIS", *("-D"+d for d in defines), *("-I"+d for d in places),
                                    "-s", "verilog2lean_replay", "-o", str(tmp/"run"), str(path), *sources],
                                   capture_output=True, text=True, timeout=timeout)
                if not p.returncode:
                    break
                bad = {lines[int(k)] for k in re.findall(re.escape(str(path)) + r":(\d+):", p.stderr) if int(k) in lines}
                if not bad - skipped:
                    return dict(status="the simulator rejects the source", detail=p.stderr[:400])
                skipped |= bad      # Names that are no variables for the simulator.
            else:
                return dict(status="the simulator rejects the test bench")
            p = subprocess.run([play, "-n", str(tmp/"run")], capture_output=True, text=True, timeout=timeout)
            log, unknown = p.stdout, sorted(set(re.findall(r"(\$\w+)[^\n]*(?:not defined|not implemented)", p.stdout + p.stderr)))
    except subprocess.TimeoutExpired:
        return dict(status="the simulator took too long")
    except Unsupported as e:
        return dict(status=f"not replayed: {e}")
    where = re.match(r"(.*?):(\d+)", trace["source"] or "")
    if unknown:
        return dict(status=f"the simulator does not know {', '.join(unknown)}")
    if DONE not in log or not where:
        return dict(status="the simulation did not end")
    differs = re.findall(r"^DIFFERS (\d+) (\S+) (\S+)", log, re.M)
    # What fails in each sample, as file, line and value.
    events = [re.findall(r"^FAILS (\d+):(-?\d+) (\w)", part, re.M) for part in re.split(r"^SAMPLE \d+$", log, flags=re.M)[1:]]
    names = [Path(f).name for f in files]
    goal = lambda x: names[int(x[0])] == Path(where[1]).name and x[1] == where[2]
    fails = any(goal(x) and x[2] == "0" for x in events[trace["failing_sample"]])
    broken = sorted({f"{names[int(x[0])]}:{x[1][1:]}" for e in events[:trace["failing_sample"]+1] for x in e if x[1][0] == "-" and x[2] == "0"})
    result = dict(status="confirmed" if fails and not broken else "not confirmed", registers_not_compared=sorted(skipped))
    if differs:         # For example values from before an asynchronous reset, which the run may still show.
        result["differences"] = [dict(sample=int(t), register=r, simulator=v) for t, r, v in differs[:10]]
    if broken:
        result["broken_assumptions"] = broken
    if not fails:
        result["detail"] = "the assertion did not fail in the simulator"
    return result


def main():
    from .replay import rebuild
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("model", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    try:
        c, meta = rebuild(args.model)
        report = json.loads(args.report.read_text())
        for n, trace in enumerate(report.get("failures", ()), 1):
            bench = args.report.with_name(f"{args.report.stem}_failure_{n}.sv")
            print(f"{trace['assertion']}: {replayed(c, meta, trace, bench)['status']}, test bench {bench}")
    except (OSError, ValueError, KeyError) as e:
        parser.exit(1, f"Replay failed: {e}\n")


def replayed(c, meta, trace, bench=None):
    """Replay a run of a saved model."""
    return confirm(c.info, [s["path"] for s in meta["sources"]], meta["top"], meta["parameters"], meta["defines"],
                   meta.get("elaboration", {}).get("incdirs", ()), trace, bench)


if __name__ == "__main__":
    main()
