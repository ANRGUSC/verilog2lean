"""Compile one self-contained VHDL design and require a Lean certificate."""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import time
from tempfile import TemporaryDirectory

from verilog2lean import known, prove
from verilog2lean.__main__ import translate
from verilog2lean.frontend import digest
from verilog2lean.expr import Unsupported
from .canonical import certificate


def identifier(name):
    if not re.fullmatch(r"[a-zA-Z](?:_?[a-zA-Z0-9])*", name):
        raise Unsupported("expected a basic VHDL identifier")
    return name.lower()


def generics(values):
    result = {}
    for item in values:
        name, value = item.split("=", 1)
        key = identifier(name)
        if key in result or not re.fullmatch(r"-?[0-9]+|true|false", value, re.I):
            raise Unsupported("duplicate generic or non-integer/non-boolean value")
        result[key] = value.lower()
    return result


def preflight(data):
    """Conservative lexical guard. Full HDL elaboration remains external."""
    if not data.isascii() or b"\0" in data:
        raise Unsupported("use ASCII VHDL")
    # Check directives before removing comments, including tool vendor forms.
    if re.search(rb"translate[_ ](?:off|on)|--\s*(?:psl|pragma|synthesis|synopsys)\b|/\*|\*/|[\\`%]", data, re.I):
        raise Unsupported("unsupported pragma, PSL, extended name or lexical construct")
    # An ordinary comment is safe to strip only outside strings.
    body = re.sub(rb'"(?:""|[^"\r\n])*"|--[^\r\n]*',
                  lambda m: b" " if m[0].startswith(b"--") else m[0], data)
    if re.search(rb"\b(?:wait|after|inertial|transport|reject|disconnect|force|release|"
                 rb"assert|report|assume|cover|restrict|fairness|property|sequence|psl|"
                 rb"shared|protected|file|textio|access|foreign|attribute|inout|buffer|"
                 rb"impure|postponed|unaffected|configuration|units|vunit|guarded)\b|"
                 rb"'[uUxXzZhHwWlL-]'|\"[^\"]*[uUxXzZhHwWlL-][^\"]*\"", body, re.I):
        raise Unsupported("timing, effects, assertions, external behavior or nonbinary data")
    for libraries in re.findall(rb"\blibrary\s+([^;]+);", body, re.I):
        if any(lib.strip().lower() not in (b"ieee", b"work", b"std") for lib in libraries.split(b",")):
            raise Unsupported("external VHDL library")


def synthesize(sources, top, params, timeout):
    path = shutil.which(os.environ.get("GHDL", "ghdl"))
    if not path:
        raise Unsupported("GHDL not found")
    exe = str(Path(path).absolute())
    version = subprocess.check_output([exe, "--version"], timeout=timeout, text=True)
    with TemporaryDirectory() as directory:
        files = []
        for number, source in enumerate(sources):
            preflight(source)
            name = f"src{number}.vhd"
            (Path(directory) / name).write_bytes(source)
            files.append(name)
        flags = ["--synth", "--std=08", "--out=verilog"]
        flags.extend(f"-g{k}={v}" for k, v in sorted(params.items()))
        flags.extend([*files, "-e", top])
        p = subprocess.run([exe, *flags], cwd=directory, capture_output=True, timeout=timeout)
    if p.returncode or p.stderr.strip() or not p.stdout.strip():
        raise Unsupported("GHDL failed or emitted diagnostics: " + p.stderr[-2000:].decode(errors="replace"))
    return p.stdout, dict(ghdl_version=version.splitlines()[:3], argv=flags,
                          launcher_sha256=digest(Path(exe).read_bytes()),
                          verilog_sha256=digest(p.stdout))


def audit(log, expected):
    rows = re.findall(r"^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
                      log, re.MULTILINE)
    deps = {x.strip() for _, axioms in rows for x in axioms.split(",") if x.strip()}
    if sorted(k for k, _ in rows) != sorted(expected):
        raise Unsupported("missing or duplicate theorem audit")
    if deps - {"propext", "Classical.choice", "Quot.sound"}:
        raise Unsupported("unexpected proof dependencies")
    return sorted(deps)


def check(args, result):
    top = identifier(args.top)
    params = generics(args.generic)
    canonical = args.mode == "canonical"
    if canonical and (len(args.files) != 1 or params or args.events):
        raise Unsupported("canonical mode requires one source and no generics or event inputs")
    src = [f.read_bytes() for f in args.files]
    result.update(mode=args.mode, top=top, generics=params, events=args.events,
                  sources=[dict(path=str(f), sha256=digest(s)) for f, s in zip(args.files, src)],
                  source_alignment="unresolved" if canonical else "trusted synthesis")
    props = []
    if args.contract:
        content = args.contract.read_bytes()
        result["contract_sha256"] = digest(content)
        props = json.loads(content, object_pairs_hook=prove.contract_object)
        if not isinstance(props, list) or not props:
            raise Unsupported("expected nonempty contract")
    verilog, details = synthesize(src, top, params, args.timeout)
    result.update(details)
    converted = args.out / "design.v"
    converted.write_bytes(verilog)
    model = args.out / "Model.lean"
    translate([converted], top, {}, [], False, model, events=args.events)
    c, meta = known.reconstruct(model)
    if meta["sources"][0]["sha256"] != digest(verilog) or meta["diagnostics"]:
        raise Unsupported("converted input mismatch or Yosys emitted diagnostics")
    result.update(yosys=meta["creator"], model_sha256=meta["lean_sha256"],
                  netlist_sha256=meta["netlist_sha256"], gates=len(c.info["gates"]),
                  registers=len(c.info["registers"]), initial_state=meta["initial_state"])
    code = known.certificate(c)
    expected = ["Generated.compiled_trace", "Generated.port_valid", "Generated.known_trace"]
    if canonical:
        source, extra = certificate(src[0], top, c)
        code = "import Verilog2Lean.Register\n" + code + source
        expected.extend(extra)
        expected += ["Verilog2Lean.VHDL.Term.lower_correct", "Generated.source_exact",
                     "Generated.source_trace"]
    if props:
        code += "\nnamespace Generated\nset_option linter.unusedSimpArgs false\n"
        for i, prop in enumerate(props, 1):
            label = f"property_{i}"
            code += prove.proof(c, prop, label) + "\n"
            expected.append("Generated." + label + ("" if prop["kind"] == "equation" else "_always"))
        code += "end Generated\n"
    target = args.out / "Certificate.lean"
    target.write_text(code)
    result.update(expected=expected, certificate_sha256=digest(code.encode()),
                  lean=subprocess.check_output(["lean", "--version"], text=True, timeout=args.timeout).strip())
    proc = subprocess.run(["lean", "-s", "64000", "-DwarningAsError=true", str(target)],
                          env=dict(os.environ, LEAN_PATH=str(Path(".lake/build/lib/lean").absolute())),
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=args.timeout)
    (args.out / "lean.log").write_text(proc.stdout)
    if proc.returncode:
        raise Unsupported(f"Lean exit {proc.returncode}, see {args.out}/lean.log")
    result["dependencies"] = audit(proc.stdout, expected)
    if ([f.read_bytes() for f in args.files] != src or converted.read_bytes() != verilog or
            target.read_text() != code or digest(model.read_bytes()) != meta["lean_sha256"] or
            (args.contract and digest(args.contract.read_bytes()) != result["contract_sha256"])):
        raise Unsupported("input or artifact changed during verification")
    if canonical:
        result["source_alignment"] = ("kernel-checked synchronous feedback trace" if extra else
                                      "kernel-checked canonical unsigned assignment")
    result["status"] = "checked"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    parser.add_argument("--top", required=True)
    parser.add_argument("--out", required=True, type=Path, help="new output directory")
    parser.add_argument("--mode", required=True, choices=["canonical", "synthesis"])
    parser.add_argument("-g", "--generic", action="append", default=[])
    parser.add_argument("--contract", type=Path)
    parser.add_argument("--events", action="store_true")
    parser.add_argument("--timeout", type=int, default=180)
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("positive timeout required")
    try:
        args.out.mkdir(parents=True, exist_ok=False)
    except OSError as e:
        parser.exit(1, f"Use a fresh output directory: {e}\n")
    start = time.monotonic()
    report = args.out / "report.json"
    result = dict(status="unresolved", tokens=None)
    report.write_text(json.dumps(result) + "\n")
    try:
        check(args, result)
    except (ValueError, TypeError, KeyError, OSError, subprocess.SubprocessError) as e:
        result["error"] = str(e)
        parser.exit(1, f"VHDL verification failed: {e}\n")
    finally:
        result.update(seconds=time.monotonic()-start,
                      peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        report.write_text(json.dumps(result, indent=2) + "\n")
    print(report.read_text(), end="")


if __name__ == "__main__":
    main()
