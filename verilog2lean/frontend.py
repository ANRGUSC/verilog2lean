"""Elaborate the synthesis subset. Reject ambiguous interfaces and tool failures."""
from dataclasses import asdict, dataclass, fields
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from .expr import Unsupported
from .processes import scan
from .sva import convert
from .sources import active, audit_source, dependencies, opened, simple
from .syntax import misplaced, modules, written
from .tools import paths, yosys


def digest(data):
    return hashlib.sha256(data).hexdigest()


def ident(x):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", x):
        raise Unsupported(f"expected a plain identifier, got {x!r}")
    return x


@dataclass(frozen=True)
class Options:
    """Every choice that affects elaboration. Stored in the model's sidecar."""
    sv2v: bool = False
    slang: bool = False
    single_unit: bool = False
    defer: bool = False
    yosys_memory_mib: int | None = None
    incdirs: tuple = ()
    zero_delay: bool = False
    pragmas: bool = False
    implicit_nets: bool = False
    late_declarations: bool = False
    edge_order: bool = False
    full_sensitivity: bool = False
    undriven: bool = False
    tristate: bool = False
    expand_memory: bool = False

    @classmethod
    def load(cls, meta):
        known = {f.name for f in fields(cls)}
        saved = meta.get("elaboration", {})
        if set(saved) - known:
            raise Unsupported("unknown elaboration option in metadata")
        return cls(**dict(saved, incdirs=tuple(saved.get("incdirs", ()))))


# Diagnostics are rejected unless one of these patterns explains them.
BENIGN = [
    r"Encountered `(?:full_case|parallel_case)' comment",  # Removed before synthesis.
    r'Selection "t:\$check" did not match any object',
    r"Replacing memory \S+ with list of registers",
    r"Resizing cell port \S+ from \d+ bits to \d+ bits",
    r"reg '[^']*' is assigned in a continuous assignment",
    r"wire '[^']*' is assigned in a block",
    # Yosys reports loops through whole words. Lowering splits words into bits
    # and refuses every cycle that remains.
    r"found logic loop in module",
    r"Async reset value .* is not constant",  # Becomes $aldff, whose load data is modeled.
    r"converting real value",  # Only in modules out of use, see real_numbers.
    r"\[-W[\w-]+\]\s*$",  # Remarks of slang on code whose meaning the standard fixes.
    r"asynchronous load value missing for variable",  # The register keeps its value during reset.
    r"non-edge sensitivity on a signal will be synthesized as @\*",  # See judge_processes.
    r"select out of bounds on signal|select \[[^\]]*\] out of bounds on signal",  # Unknown bits, which need --nondet.
    r"Ignoring assignment to constant bits",  # A write out of range has no effect.
    r'does not allow "restrict" without "property"',
    r"Latch inferred for signal",  # A warning since Yosys 0.72. Lowering refuses a latch without --latches.
    r"Complex async reset for dff",  # Set and clear on one flop, see differential/hardware.
]
ALLOWED = dict(
    tristate=[r"Yosys has only limited support for tri-state logic"],
    undriven=[r"[Ww]ire \S+(?: \[[\d:]+\])? is used but has no driver"],
    implicit_nets=[r"Identifier `\\[A-Za-z_][\w$]*' is implicitly declared"],
    pragmas=[r"Encountered `translate_o(?:ff|n)' comment"],
)


def misread(stderr):
    """A member such as fifo[0].addr that the parser took for a new net."""
    for name in re.findall(r"Identifier `([^']*)' is implicitly declared", stderr):
        if not re.fullmatch(r"\\[A-Za-z_][\w$]*", name):
            raise Unsupported(f"the front end does not resolve {name.lstrip(chr(92))} and would invent a net for it")


def triage(stderr, options):
    misread(stderr)
    allowed = BENIGN + [p for key, ps in ALLOWED.items() if getattr(options, key) for p in ps]
    for line in stderr.splitlines():
        if not re.match(r"\s*warning\b|.*\b(?:warning|error):", line, re.I):
            continue
        if re.search(r"^\s*Warning: found \d+ problems|^\s*\d+ warning", line, re.I):
            continue
        if any(re.search(p, line) for p in allowed):
            continue
        for key, ps in ALLOWED.items():
            if any(re.search(p, line) for p in ps):
                raise Unsupported("unsafe Yosys diagnostic: " + stderr[-1800:], need=key)
        raise Unsupported("unsafe Yosys diagnostic: " + line + "\n" + stderr[-1800:])


REAL = re.compile(r"\breal(?:time)?\b|\$(?:rtoi|itor|ln|log10|exp|sqrt|pow|floor|ceil|bitstoreal)\b"
                  r"|(?<![\w.'])\d[\d_]*(?:\.\d[\d_]*(?:e[+-]?\d+)?|e[+-]?\d+)\b", re.I)


NOISE = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\\n]|\\.)*"|`timescale[^\n]*|\bspecify\b.*?\bendspecify\b', re.S)


def reached(texts, top, clean):
    """The text of the modules below the top and outside all modules, as (file, text)."""
    bodies, outside = {}, []
    for path, source in texts.items():
        plain = clean(NOISE.sub(" ", source.decode(errors="replace")))
        whole = r"\bmodule\s+(?:automatic\s+|static\s+)?([A-Za-z_][\w$]*)(.*?)\bendmodule\b"
        for m in re.finditer(whole, plain, re.S):
            bodies.setdefault(m[1], []).append((path, m[2]))
        outside.append((path, re.sub(whole, " ", plain, flags=re.S)))
    seen, todo = set(), [top]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        for path, body in bodies.get(name, ()):
            outside.append((path, body))
            todo += set(re.findall(r"[A-Za-z_][\w$]*", body)) & bodies.keys()
    return outside


def constant_ones(texts, top):
    """The first '1 that may give a parameter or an enumeration member its value, or None."""
    for path, body in reached(texts, top, lambda x: x):
        for m in re.finditer(r"(?<![\w)'])'1(?!\w)", body):
            start = max(body.rfind(x, 0, m.start()) for x in (";", "`define"))
            if re.search(r"\b(?:parameter|localparam|enum)\b|#\s*\(|`define", body[max(start, 0):m.start()]):
                return f"{path}: {' '.join(body[max(start+1, m.start()-40, 0):m.end()].split())}"
    return None


@functools.lru_cache(maxsize=None)
def drops_ones():
    """Whether this Yosys reads `localparam logic [7:0] x = '1` as 1. Version 0.52 does, 0.72 does not."""
    with TemporaryDirectory(dir=".") as td:
        path = Path(td)/"probe.sv"
        path.write_text("module probe(output [7:0] y); localparam logic [7:0] x = '1; assign y = x; endmodule\n")
        out, tool = path.with_suffix(".json"), executable(False)
        subprocess.run([tool, "-q", "-p", paths(tool, f"read_verilog -sv {path}; proc; write_json {out}")], check=True, capture_output=True, timeout=120)
        return json.loads(out.read_text())["modules"]["probe"]["ports"]["y"]["bits"] != ["1"]*8


WIDENED = re.compile(r"Resizing cell port (\S+) from (\d+) bits to (\d+) bits")
# The value of these cells has the same bits in a wider context, once their operands do.
STEADY = {"$mux": "AB", "$and": "AB", "$or": "AB", "$xor": "AB", "$pos": "A", "$sshr": "A"}
UNSIGNED = {"$shr": "A", "$div": "AB", "$mod": "AB"}
GROWS = {"$add", "$sub", "$mul", "$neg", "$not", "$xnor", "$shl", "$sshl", "$pow", "$divfloor", "$modfloor", *UNSIGNED}


def narrow_ports(log, rtlil):
    """Input ports whose expression loses bits. The standard makes a connection an assignment,
    so in `.sum(a + b)` the width of the port counts and the carry is kept. The Yosys parser
    computes the expression in its own width and extends the result. The text is RTLIL after `hierarchy`."""
    widened = {m[1] for m in WIDENED.finditer(log) if int(m[3]) > int(m[2])}
    if not widened:
        return []
    found = []
    for m in re.finditer(rf"^module (\S+)\n(.*?)^end$", rtlil, re.M | re.S):
        cells, source = [], {}
        for cell in re.finditer(rf"^  cell (\S+) (\S+)\n(.*?)^  end$", m[2], re.M | re.S):
            pins = dict(re.findall(r"^    connect \\(\S+) (.*)$", cell[3], re.M))
            signed = "1" in re.findall(r"^    parameter (?:signed )?\\A_SIGNED (\S+)$", cell[3], re.M)
            cells.append((cell[1], cell[2], pins))
            if cell[1].startswith("$") and "Y" in pins:
                source[pins["Y"]] = (cell[1], pins, signed)
        def grows(text, seen=()):
            for wire in re.findall(r"\$\S+", text):
                kind, pins, signed = source.get(wire, (None, {}, False))
                if kind in GROWS and (kind not in UNSIGNED or signed):
                    return True
                if wire not in seen and any(grows(pins.get(k, ""), (*seen, wire)) for k in {**STEADY, **UNSIGNED}.get(kind, "")):
                    return True
            return False
        for _, cell, pins in cells:
            for pin, text in pins.items():
                where = f"{m[1].removeprefix(chr(92))}.{cell.removeprefix(chr(92))}.{pin}"
                if where in widened and grows(text):
                    found.append(where)
    return found


def real_numbers(texts, top):
    """The first use of real arithmetic in the modules below the top or outside all modules,
    apart from delays. Yosys reads an unsigned constant with a leading one, such as 8'hff,
    as negative next to a real number."""
    delay = re.compile(r"#\s*[\d_.]+(?:e[+-]?\d+)?\s*(?:[munpf]?s)?\b|'s?[hbod]\s*[\w?]+", re.I)
    outside = reached(texts, top, lambda x: delay.sub(" 0", x))
    for path, body in outside:
        m = REAL.search(body)
        if m:
            return f"{path}: {m[0]}"
    return None


def copied(texts, top):
    """An inout argument, which is copied in and out (IEEE 1800-2017, 13.5). Yosys only copies it out,
    and sv2v turns it into an output."""
    for path, body in reached(texts, top, lambda x: x):
        for m in re.finditer(r"\b(task|function)\b.*?\bend\1\b", body, re.S):
            if re.search(r"\binout\b", m[0]):
                return f"does not copy an inout argument in ({path}: {' '.join(m[0].split()[:4])})"
    return None


TYPED = r"(?:byte|shortint|int|integer|longint)"


def misparsed(texts, top):
    """A construct in the modules in use whose value the Yosys parser changes, or None.
    A cast to a type gets the sign of that type (IEEE 1800-2017, 6.24.1). Yosys only changes the width."""
    outside = reached(texts, top, lambda x: x)
    names = {m[1] for _, body in outside for m in re.finditer(r"\btypedef\b[^;{]*(?:\{[^}]*\})?\s*(\w+)\s*;", body)}
    cast = re.compile(rf"\b(?:{'|'.join([TYPED, *map(re.escape, sorted(names))])})\s*'\s*\(")
    for path, body in outside:
        if m := cast.search(body):
            return f"casts to a type without its sign ({path}: {m[0]}...)"
    return None


RTLIL_LINE = re.compile(r"\s*(?:(?:attribute|parameter|autoidx|metadata|twines|root|suffix|module|wire|memory|cell|connect|end"
                        r"|process|assign|switch|case|sync|update|memwr)\b.*|#.*)?")
RTLIL_PIN = re.compile(r"""    connect \\\S+(?: (?:[{}]|\d+(?:'[01xzm-]+)?|"(?:[^"\\]|\\.)*"|\\\S+|\$(?!\w+@\d+(?:\s|$))\S+|\[\d+(?::\d+)?\]))+""")


def unknown_form(text):
    raise Unsupported(f"this Yosys writes RTLIL in an unknown form ({text}); use the slang front end")


def named(rtlil):
    """RTLIL with the names in place. Yosys 0.72 keeps them in a table and writes `$priv@7`, with the name in a comment.
    The searches below find nothing in a form that they do not know, so such a line is refused."""
    names, lines = {}, []
    for line in rtlil.split("\n"):
        keys = []
        if m := re.fullmatch(r'    (?:root|suffix) (\d+) (?:(\d+) )?"(.*)"', line):
            keys = [m[2]] if m[2] else []
            names[m[1]] = names.get(m[2], "") + re.sub(r"\\(.)", r"\1", m[3])
        elif re.match(r"module|  cell|    connect", line):
            keys = re.findall(r"(?<!\S)\$(?:priv|pub)@(\d+)", line)
        known = RTLIL_LINE.fullmatch(line) and names.keys() >= set(keys)
        if known and keys and not m:      # The table leaves out the backslash of a name of the source.
            line = re.sub(r"\$(priv|pub)@(\d+)", lambda m: "\\"*(m[1] == "pub") + names[m[2]], line.split("  # ")[0])
        if not known or line.startswith("    connect") and not RTLIL_PIN.fullmatch(line):
            unknown_form(line.strip()[:80])
        lines.append(line)
    return "\n".join(lines)


def arithmetic(rtlil, source):
    """The cells $add, $sub and $mul that compute a place in a vector, as {output: (kind, pins, sizes, file)}.
    The others are operators of the source (`written`). Yosys 0.52 gives line 0 to its own cells, Yosys 0.72 the
    place of the select. Only its $mul has the place of the index, which can be a product too. The text is from `named`."""
    cells = {}
    for notes, kind, body in re.findall(r"((?:^  attribute .*\n)*)^  cell \$(add|sub|mul) \$\S+\n((?:    .*\n)*)  end$", rtlil, re.M):
        place = re.search(r'^  attribute \\src "(.*)"$|$', notes, re.M)[1]      # Yosys leaves it out in some selects that are read.
        pins = dict(re.findall(r"^    connect \\(\w+) (.*)$", body, re.M))
        cells[pins.get("Y")] = kind, pins, dict(re.findall(r"^    parameter \\(\w+) (\d+)$", body, re.M)), place
    if len(cells) != len(re.findall(r"^\s*cell \$(?:add|sub|mul)\s+(?!\\)", rtlil, re.M)):
        unknown_form("arithmetic cells")
    found = {}
    for name, (kind, pins, sizes, place) in cells.items():
        inner, *_, spot = cells.get(pins.get("A"), (None, None))
        if (kind, place) in source and (kind, inner, spot) != ("mul", "mul", place):
            continue
        if not re.search(r":\d+\.\d+-\d+\.\d+$", place or ":0.0-0.0") or not {"A", "B", "Y", "A_WIDTH", "B_WIDTH"} <= pins.keys() | sizes.keys():
            unknown_form(f"${kind} at {place}")
        found[name] = f"${kind}", pins, sizes, (place or "no file:").rsplit(":", 1)[0]
    return found


def low_selects(rtlil, cells):
    """Writes such as `o[i -: 4] = v` that may begin below the vector, as places in the text.
    The bits inside the range are written (IEEE 1800-2017, 11.5.1). Yosys computes the low end in
    32 unsigned bits and loses the whole write."""
    wide = re.findall(r"^    connect \\A \{ 1'0 (\S+) \}$", rtlil, re.M)
    return [cells[x][3] for x in wide if x in cells and cells[x][0] == "$sub"]


def crossings(cells, partial):
    """Selects such as `p[i][j]` whose inner index may leave its dimension, as places in the text.
    Such a bit does not exist: a write to it is dropped, a read is x (IEEE 1800-2017, 11.5.1).
    Yosys takes the next element, as it adds up one position in the whole vector. A plain index
    that is too narrow to leave its dimension is safe, unless the text has part selects like
    `[i][j +: 4]` (`partial`)."""
    fixed = lambda x: re.fullmatch(r"\d+(?:'[01]+)?", x)
    size = lambda x: int(x.split("'")[-1], 2 if "'" in x else 10)
    def stride(x):      # The size of the element that the outer index chooses.
        kind, pins, *_ = cells.get(x, (None, {}))
        return size(pins["B"]) if kind == "$mul" and fixed(pins["B"]) else None
    def chosen(x):      # Whether an outer index has a part in this place.
        kind, pins, *_ = cells.get(x, (None, {}))
        return bool(stride(x)) or kind == "$add" and bool(chosen(pins["A"]) or fixed(pins["A"]) and size(pins["A"]))
    def most(x, width):     # One more than the largest position that an index reaches.
        kind, pins, sizes, _ = cells.get(x, (None, {}, {}, None))
        if kind == "$mul" and fixed(pins["B"]):
            return size(pins["B"]) << int(sizes["A_WIDTH"])
        return 1 << width if not x.startswith("$") else 1 << 64
    found = []
    for name, (kind, pins, sizes, file) in cells.items():
        if kind != "$add" or fixed(pins["B"]) or not chosen(name):
            continue
        room = stride(pins["A"]) or 0
        if partial or sizes.get("B_SIGNED") == "1" or most(pins["B"], int(sizes["B_WIDTH"])) > room:
            found.append(file)
    return found


def judge_processes(source, path, top, options):
    """Name each process whose simulation can differ from the netlist."""
    races, missing, unread, pairs = scan(source.decode(errors="replace"), top)
    show = lambda rows: ", ".join(f"{m}.{v}" for m, v in rows[:6])
    if races and not options.edge_order:
        raise Unsupported(f"blocking assignment on an edge is read elsewhere, so simulators may disagree: {show(races)} in {path}",
                          need="edge_order")
    if missing and not options.full_sensitivity:
        raise Unsupported(f"read but not in the sensitivity list: {show(missing)} in {path}", need="full_sensitivity")
    rows = [dict(path=path, reading="edge_order", module=m, name=v) for m, v in races]
    rows += [dict(path=path, reading="full_sensitivity", module=m, name=v) for m, v in missing]
    rows += [dict(path=path, reading="level_controls", module=m, name=v) for m, v in pairs]
    return rows + [dict(path=path, reading="not scanned", module=m) for m in unread]


def place_copies(rewritten, folder):
    """Write changed sources below a directory. The base names stay."""
    copies = {}
    for n, (path, text) in enumerate(rewritten.items()):
        copy = Path(folder)/f"sva{n}"/Path(path).name
        copy.parent.mkdir()
        copy.write_text(text, errors="surrogateescape")
        copies[path] = str(copy)
    return copies


def convert_sv(args, defines, incdirs, timeout):
    """Run only when explicitly selected. Record both sides of this trust boundary."""
    tool = shutil.which(os.environ.get("SV2V", "sv2v"))
    if not tool:
        raise Unsupported("--sv2v requested but sv2v was not found")
    version = subprocess.check_output([tool, "--version"], timeout=timeout, text=True).strip()
    # Preserve assertion and severity statements for the downstream parser.
    # Mirror read_verilog's predefined macros during SV preprocessing.
    macros = list(dict.fromkeys(["SYNTHESIS", "YOSYS", *defines]))
    options = ["--exclude=Assert", "--exclude=SeverityTask", *("-D"+m for m in macros),
               *("-I"+d for d in incdirs)]
    p = subprocess.run([tool, *options, *args], capture_output=True, timeout=timeout)
    if p.returncode or p.stderr.strip() or not p.stdout.strip():
        raise Unsupported("sv2v failure or diagnostic: "+p.stderr[-1800:].decode(errors="replace"))
    return p.stdout, dict(version=version, options=options, binary_sha256=digest(Path(tool).read_bytes()),
                          output_sha256=digest(p.stdout), output_bytes=len(p.stdout))


def executable(slang):
    if slang:
        # YoWASP distributes a Yosys build that contains the slang front end.
        return os.environ.get("YOSYS_SLANG", "yowasp-yosys")
    return yosys()


HINTS = re.compile(rb"^[ \t]*attribute \\(?:full|parallel)_case\b[^\n]*\n", re.M)


def hinted(sources, options):
    """May the case statements carry unique, priority or directive hints?"""
    words = rb"\b(?:unique0?|priority|full_case|parallel_case)\b"
    return options.slang or any(re.search(words, s) for s in sources)


def shifts():
    """Split shift counts that Yosys would fold through a 32-bit signed number."""
    return f"techmap -map {simple(os.path.relpath(Path(__file__).with_name('shifts.v')))}"


def passes(options, asserted=False):
    """Netlist passes shared by all front ends.

    `check` precedes every optimization, which could resolve a multiply driven
    net to a constant. All optimizations keep don't-care bits. A plain
    `opt -full` replaces them and yields theorems about values that the source
    leaves unknown. Memory lowering retains bypass logic. No setundef, forced
    resets, assume constraints, or ALTOPS rewriting."""
    steps = [shifts(), "proc", "flatten"]
    if options.zero_delay:
        steps.append("delete t:$specify2 t:$specify3 t:$specrule")
    if asserted:
        # Otherwise two assertions of the same condition become one, and a name is lost.
        steps.append("setattr -set keep 1 t:$check")
    if options.tristate:
        steps.append("tribuf -merge -logic")
    # Removing logic that nothing reads cannot hide a conflict on a live net.
    # It drops loop variables that several processes share.
    steps += ["opt_clean", "check", "opt_expr -keepdc", "opt_clean"]
    # Port sharing would mix the bits of separate writes and hide their enables.
    # Priority masks stay as the processes imply them. A missing priority means
    # that the source leaves a collision open, which lowering represents.
    # `opt_mem` stays out. It turns a memory bit that is only ever written with 0
    # into the constant 0, although its value before the first write is open.
    steps.append("memory_collect")
    if options.expand_memory:
        steps.append("memory_map -keepdc")
    return "; ".join(steps + ["opt -keepdc", "check"])


def elaborate(files, top, params, defines, timeout=120, *, options=None, **legacy):
    options = options or Options(**legacy)
    top = ident(top)
    if options.sv2v and options.slang:
        raise Unsupported("choose one SystemVerilog front end")
    args = [simple(Path(f)) for f in files]
    incdirs = [simple(d) for d in options.incdirs]
    deps, missing = dependencies(args, incdirs, digest)
    source_notes = []
    shared = not (options.sv2v or options.slang) or options.single_unit
    readings = []
    texts = active(args, incdirs, defines, shared)
    for path, source in texts.items():
        notes = audit_source(source, path, options.zero_delay, options.pragmas)
        readings += judge_processes(source, path, top, options)
        if notes:
            source_notes.append({"path": path, "occurrences": notes})
    number = None if options.slang else real_numbers(texts, top)
    if number:
        raise Unsupported(f"Yosys may misread arithmetic with real numbers ({number}); use the slang front end")
    ones = None if options.slang or options.sv2v else constant_ones(texts, top)
    if ones and drops_ones():
        raise Unsupported(f"this Yosys reads '1 as 1 in a constant ({ones}); use the slang front end or a newer Yosys")
    wrong = None if options.slang else copied(texts, top) or (None if options.sv2v else misparsed(texts, top))
    if wrong:
        raise Unsupported(f"Yosys {wrong}; use the slang front end")
    # Concurrent assertions become immediate ones in a copy of the file.
    rewritten, reworded = {}, []
    for path in args:
        if re.search(rb"\bproperty\b", texts.get(path, b"")):
            text, rows = convert(Path(path).read_text(errors="surrogateescape"))
            reworded += [dict(path=path, **row) for row in rows]
            if not any("refused" in row for row in rows):
                rewritten[path] = text
    sources = [{"path": path, "sha256": digest(Path(path).read_bytes())} for path in args]
    flags = " ".join(["-D"+ident(name) for name in defines] + ["-I"+d for d in [*incdirs, *(str(Path(p).parent) for p in rewritten)]])
    originals = args
    args = [f"@{n}@/{Path(path).name}" if path in rewritten else path for n, path in enumerate(args)]
    converted = converter = None
    if options.sv2v:
        with TemporaryDirectory(dir=".") as td:
            copies = place_copies(rewritten, td)
            places = incdirs + [str(Path(path).parent) for path in rewritten]
            converted, converter = convert_sv([copies.get(path, path) for path in originals], defines, places, timeout)
        wrong = misparsed({"converted.v": converted}, top)
        if wrong:
            raise Unsupported(f"Yosys {wrong}; use the slang front end")
        args, flags = ["converted.v"], ""
    check = f"hierarchy -check -top {top}"
    if options.slang:
        generics = "".join(f" -G {ident(k)}={int(v)}" for k, v in sorted(params.items()))
        # Macros and compilation-unit items stay in their file unless asked otherwise.
        unit = (" --single-unit" if options.single_unit else "") + (" --ignore-timing" if options.zero_delay else "")
        unit += " --allow-use-before-declare" if options.late_declarations else ""
        read = (f"read_slang --no-proc -j 1 --unroll-limit 65536{unit} --top {top} -D SYNTHESIS=1 -D YOSYS=1 {flags}{generics} {' '.join(args)}")
        config = check
    else:
        implicit = "" if options.implicit_nets else " -noautowire"
        if options.defer:
            # Avoid first expanding a potentially enormous default instance.
            flags = "-defer " + flags
            config = check + "".join(f" -chparam {ident(k)} {int(v)}" for k, v in sorted(params.items()))
        else:
            config = " ".join(f"-set {ident(name)} {int(v)}" for name, v in sorted(params.items()))
            config = (f"chparam {config} {top}; " if config else "") + check
        read = f"read_verilog -sv{implicit} {flags} {' '.join(args)}"
    staged = hinted(texts.values(), options)
    begin, rest = f"{read}; {config}", passes(options, any(re.search(rb"\bassert\b", t) for t in texts.values()))
    # A simulator takes the first matching branch, also under `unique` and
    # `parallel_case`. Synthesis may drop that order, so the hints go first.
    script = f"{begin}; [remove full_case and parallel_case]; {rest}" if staged else f"{begin}; {rest}"
    with TemporaryDirectory(dir=".") as td:
        dst = Path(td)/"net.json"
        tool = executable(options.slang)
        if os.path.dirname(tool):
            tool = str(Path(tool).resolve())
        elif not shutil.which(tool):
            raise Unsupported(f"{tool} was not found")
        copies = {} if options.sv2v else place_copies(rewritten, td)
        def settled(text, back=False):
            """Commands name a copy by a mark, so that they do not depend on the directory."""
            if options.sv2v and not back:       # Yosys runs in the directory of the converted source.
                text = text.replace(shifts(), "techmap -map split-shifts.v")
            for n, path in enumerate(originals):
                if path in copies:
                    text = text.replace(copies[path], path) if back else text.replace(f"@{n}@/{Path(path).name}", copies[path])
            return text
        if converted is not None:
            # A stable relative name keeps Yosys source annotations reproducible.
            (Path(td)/"converted.v").write_bytes(converted)
            (Path(td)/"split-shifts.v").write_bytes(Path(__file__).with_name("shifts.v").read_bytes())
            for row in deps:
                literal = row.get("literal")
                if literal and not literal.startswith("/") and ".." not in literal:
                    image = Path(td)/literal
                    image.parent.mkdir(parents=True, exist_ok=True)
                    image.write_bytes(Path(row["path"]).read_bytes())
        place = lambda name: name if options.sv2v else str(Path(td)/name)
        home, known = Path(td).resolve(), {str(Path(row["path"]).resolve()) for row in [*sources, *deps]} | {str(Path(__file__).with_name("shifts.v").resolve())}
        def record_opened(makefile):
            """Add what Yosys read under a name that the source computes, such as a parameter with the name of a memory image."""
            for name in opened(makefile):
                path = (home if options.sv2v else Path(".")).joinpath(name).resolve()
                if path.is_file() and (path.is_relative_to(home) or str(path) in known):
                    continue
                if not path.is_file():      # `techmap` goes on without a word if it finds no map.
                    raise Unsupported(f"Yosys did not find {name}")
                known.add(str(path))
                deps.append(dict(path=simple(os.path.relpath(path)), kind="data", sha256=digest(path.read_bytes())))
                deps.sort(key=lambda row: row["path"])
        def yosys(commands):
            command = [tool, "-q", "-E", paths(tool, place("files.d")), "-p", paths(tool, settled(commands))]
            mib = options.yosys_memory_mib
            if mib is not None:
                if mib <= 0:
                    raise Unsupported("Yosys memory limit must be positive")
                command = ["prlimit", f"--as={mib * 1024**2}", "--", *command]
            p = subprocess.run(command, cwd=td if options.sv2v else None, capture_output=True,
                               timeout=timeout, text=True, errors="replace")
            p.stderr = settled(paths(tool, p.stderr, True), True)
            if p.returncode:
                need = None
                misread(p.stderr)
                if re.search(r"implicitly declared", p.stderr) and not options.implicit_nets:
                    need = "implicit_nets"
                elif re.search(r"unsynthesizable timing control", p.stderr) and not options.zero_delay:
                    need = "zero_delay"
                elif re.search(ALLOWED["tristate"][0], p.stderr) and not options.tristate:
                    need = "tristate"       # Yosys 0.72 stops at a second driver, where 0.52 only warned.
                elif options.slang and re.search(r"used before its declaration", p.stderr) and not options.late_declarations:
                    need = "late_declarations"
                left = "; ".join(f"{r['path']}:{r['line']}: concurrent assertion with {r['refused']}" for r in reworded if "refused" in r)
                raise Unsupported("Yosys failed: "+p.stderr[-1800:]+(f"\nNot supported: {left}"[:600] if left else ""), need=need)
            record_opened(paths(tool, (Path(td)/"files.d").read_text(errors="surrogateescape"), True))
            return p.stderr
        if staged:
            log = yosys(f"{begin}; write_rtlil {place('raw.il')}")
            raw = Path(td)/"raw.il"
            raw.write_bytes(HINTS.sub(b"", raw.read_bytes()))
            log += yosys(f"read_rtlil {place('raw.il')}; hierarchy -check -top {top}; {rest}; write_json {place(dst.name)}")
        else:
            log = yosys(f"{script}; write_json {place(dst.name)}")
        triage(log, options)
        if not options.slang:
            yosys(f"tee -q -o {place('tree.txt')} {read.replace('read_verilog', 'read_verilog -dump_ast1', 1)}")
            with open(Path(td)/"tree.txt", errors="replace") as dump:
                trees = modules(dump)
        falling = any(re.search(rb"-:|\]\s*\[|\x60define", t) for t in texts.values())      # A macro can hold half a select.
        if not options.slang and (falling or WIDENED.search(log)):
            if not staged:
                yosys(f"{begin}; write_rtlil {place('raw.il')}")
            text = named((Path(td)/"raw.il").read_text(errors="replace"))
            cells = arithmetic(text, written(trees))
            low = low_selects(text, cells)
            if low:
                raise Unsupported(f"Yosys drops a write to a part select that may begin below the vector ({low[0]}); use the slang front end")
            cross = crossings(cells, any(re.search(rb"\]\s*\[[^][]*[+-]:", t) for t in texts.values()))
            if cross:
                raise Unsupported(f"Yosys lets an index leave its dimension and takes the next element ({cross[0]}); use the slang front end")
            narrow = narrow_ports(log, text)
            if narrow:
                raise Unsupported(f"Yosys drops the carry of an expression at a wider port ({', '.join(narrow[:4])}); use the slang front end")
        if not options.slang:
            wrong = misplaced(trees, top)
            if wrong:
                raise Unsupported(f"Yosys {settled(paths(tool, wrong, True), True)}; use the slang front end")
        data = dst.read_bytes()
        data = settled(paths(tool, data.decode(errors="surrogateescape"), True), True).encode(errors="surrogateescape")
        design = json.loads(data)
        if top not in design["modules"]:
            raise Unsupported("missing top after elaboration")
        m = design["modules"][top]
        if m.get("attributes", {}).get("blackbox") or m.get("memories") or m.get("processes"):
            raise Unsupported("opaque top, residual memories or processes")
        return m, dict(sources=sources, dependencies=deps, missing_includes=missing,
                       source_notes=source_notes, readings=readings, concurrent_assertions=reworded, top=top, parameters=params, defines=list(defines),
                       elaboration=json.loads(json.dumps(asdict(options))),
                       creator=design["creator"], netlist_sha256=digest(data),
                       sv2v=converter, synthesis=script, diagnostics=log.splitlines())
