"""Elaborate the synthesis subset. Reject ambiguous interfaces and tool failures."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from .expr import Unsupported


def digest(data):
    return hashlib.sha256(data).hexdigest()


def ident(x):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", x):
        raise Unsupported(f"expected a plain identifier, got {x!r}")
    return x


def convert_sv(args, defines, timeout):
    """Run only when explicitly selected. Record both sides of this trust boundary."""
    tool = shutil.which(os.environ.get("SV2V", "sv2v"))
    if not tool:
        raise Unsupported("--sv2v requested but sv2v was not found")
    version = subprocess.check_output([tool, "--version"], timeout=timeout, text=True).strip()
    # Preserve assertion and severity statements for the downstream parser.
    # Mirror read_verilog's predefined macros during SV preprocessing.
    macros = list(dict.fromkeys(["SYNTHESIS", "YOSYS", *defines]))
    options = ["--exclude=Assert", "--exclude=SeverityTask", *("-D"+m for m in macros)]
    p = subprocess.run([tool, *options, *args], capture_output=True, timeout=timeout)
    if p.returncode or p.stderr.strip() or not p.stdout.strip():
        raise Unsupported("sv2v failure or diagnostic: "+p.stderr[-1800:].decode(errors="replace"))
    if re.search(rb"\$readmem[hb]\b", p.stdout):
        raise Unsupported("external memory files in converted RTL require independent provenance")
    return p.stdout, dict(version=version, options=options, binary_sha256=digest(Path(tool).read_bytes()),
                          output_sha256=digest(p.stdout), output_bytes=len(p.stdout))


def audit_source(source, path):
    """Guard against behavior synthesis may erase before JSON emission."""
    if re.search(rb"\btranslate_(?:off|on)\b", source, re.I):
        raise Unsupported(f"translate pragmas require independent checking in {path}")
    tokens = re.sub(rb'//[^\n]*|/\*.*?\*/|"(?:[^"\\]|\\.)*"', b" ", source, flags=re.S)
    if re.search(rb"\x60include\b|\$readmem[hb]\b", tokens):
        raise Unsupported(f"use self-contained inputs without includes or external memory in {path}")
    if re.search(rb"#\s*(?![\s(])|(?:\bassign|\balways|\binitial|\bbegin|<=|=|;|@\s*\([^)]*\))\s*#"
                 rb"|\b(?:specify|endspecify|force|release|fork|join_any|join_none|tranif[01])\b", tokens):
        raise Unsupported(f"timing control or unsynthesized behavior in {path}")
    return {k: len(re.findall(rb"\b"+k.encode()+rb"\b", tokens))
            for k in ("initial", "casex", "casez", "parallel_case", "full_case", "unique", "priority")
            if re.search(rb"\b"+k.encode()+rb"\b", tokens)}


def elaborate(files, top, params, defines, timeout=120, *, sv2v=False, defer=False,
              yosys_memory_mib=None):
    top = ident(top)
    args = []
    sources = []
    source_notes = []
    for f in files:
        path = Path(f)
        if not re.fullmatch(r"[a-zA-Z0-9_./+@-]+", str(path)) or str(path).startswith("-"):
            raise Unsupported("use simple filenames without spaces or metacharacters")
        args.append(str(path))
        source = path.read_bytes()
        if sv2v and re.search(rb"\x60include\b|\btranslate_(?:off|on)\b", source):
            raise Unsupported("sv2v mode requires self-contained files without synthesis pragmas")
        notes = audit_source(source, path)
        if notes:
            source_notes.append({"path":str(path), "occurrences":notes})
        sources.append({"path": str(path), "sha256": digest(source)})
    flags = " ".join("-D"+ident(name) for name in defines)
    converted = None
    converter = None
    if sv2v:
        converted, converter = convert_sv(args, defines, timeout)
        args, flags = ["converted.v"], ""
    if defer:
        # Avoid first expanding a potentially enormous default instance.
        params_flag = "".join(f" -chparam {ident(k)} {int(v)}" for k, v in sorted(params.items()))
        config = f"hierarchy -check -top {top}{params_flag}"
        flags = "-defer " + flags
    else:
        config = " ".join(f"-set {ident(name)} {int(v)}" for name, v in sorted(params.items()))
        if config:
            config = f"chparam {config} {top}; "
        config += f"hierarchy -check -top {top}"
    # Memory lowering retains read/write logic, including bypass multiplexers.
    # No setundef, forced resets, assume constraints, or ALTOPS rewriting.
    script = (f"read_verilog -sv -noautowire {flags} {' '.join(args)}; {config}; "
              "proc; flatten; memory; opt -full; check -assert")
    with TemporaryDirectory(dir=".") as td:
        dst = Path(td)/"net.json"
        tool = os.environ.get("YOSYS", "yosys")
        if os.path.dirname(tool):
            tool = str(Path(tool).resolve())
        if converted is not None:
            # A stable relative name keeps Yosys source annotations reproducible.
            (Path(td)/"converted.v").write_bytes(converted)
        dest = dst.name if sv2v else str(dst)
        command = [tool, "-q", "-p", script+f"; write_json {dest}"]
        if yosys_memory_mib is not None:
            if yosys_memory_mib <= 0:
                raise Unsupported("Yosys memory limit must be positive")
            command = ["prlimit", f"--as={yosys_memory_mib * 1024**2}", "--", *command]
        p = subprocess.run(command, cwd=td if sv2v else None, capture_output=True, timeout=timeout, text=True)
        if p.returncode:
            raise Unsupported("Yosys failed: "+p.stderr[-1800:])
        if re.search(r"tri.state|ignored|implicitly declared|conflicting drivers|unsupported", p.stderr, re.I):
            raise Unsupported("unsafe Yosys diagnostic: "+p.stderr[-1800:])
        data = dst.read_bytes()
        design = json.loads(data)
        if top not in design["modules"]:
            raise Unsupported("missing top after elaboration")
        m = design["modules"][top]
        if m.get("attributes", {}).get("blackbox") or m.get("memories") or m.get("processes"):
            raise Unsupported("opaque top, residual memories or processes")
        return m, dict(sources=sources, source_notes=source_notes, top=top, parameters=params, defines=list(defines),
                       creator=design["creator"], netlist_sha256=digest(data),
                       sv2v=converter, defer=defer, yosys_memory_mib=yosys_memory_mib,
                       synthesis=script, diagnostics=p.stderr.splitlines())
