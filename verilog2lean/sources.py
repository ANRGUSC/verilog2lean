"""Resolve and audit every file that elaboration can read.

Each include and memory image is found with the search order that the
elaborators use, then hashed. A construct that synthesis would erase is
rejected unless the caller names the interpretation to apply."""
from pathlib import Path
import os
import re
from .expr import Unsupported

NAME = re.compile(r"[a-zA-Z0-9_./+@-]+")
COMMENTS = re.compile(rb'//[^\n]*|/\*.*?\*/|"(?:[^"\\\n]|\\.)*"', re.S)
STRINGS = re.compile(rb'//[^\n]*|/\*.*?\*/|("(?:[^"\\\n]|\\.)*")', re.S)
NOTES = ("initial", "casex", "casez", "parallel_case", "full_case", "unique", "priority")


def simple(path):
    if not NAME.fullmatch(str(path)) or str(path).startswith("-"):
        raise Unsupported("use simple filenames without spaces or metacharacters")
    return str(path)


def audit_source(source, path, zero_delay=False, pragmas=False):
    """Guard against behavior synthesis may erase before JSON emission."""
    if not pragmas and re.search(rb"\btranslate_(?:off|on)\b", source, re.I):
        raise Unsupported(f"translate pragmas require independent checking in {path}", need="pragmas")
    tokens = COMMENTS.sub(b" ", source)
    # `module m import p::*; #(parameter ...)` is a header, not a delay.
    timed = re.sub(rb"\bimport\b[^;]*;(?=\s*#\s*\()", b" ", tokens)
    timed = timed.replace(b"##", b"  ")     # A delay of a property counts clock edges.
    if re.search(rb"\b(?:force|release|fork|join_any|join_none|tranif[01])\b", timed):
        raise Unsupported(f"unsynthesized behavior in {path}")
    if not zero_delay and re.search(
            rb"#\s*(?![\s(])|(?:\bassign|\balways|\binitial|\bbegin|<=|=|;|@\s*\([^)]*\))\s*#"
            rb"|\b(?:specify|endspecify)\b", timed):
        raise Unsupported(f"timing control or unsynthesized behavior in {path}", need="zero_delay")
    return {k: n for k in NOTES
            if (n := len(re.findall(rb"\b" + k.encode() + rb"\b", tokens)))}


def literals(source, pattern):
    """String operands of a directive or system task, outside comments."""
    for hit in STRINGS.finditer(source):
        if hit[1] and re.search(pattern + rb"\s*$", source[max(0, hit.start() - 40):hit.start()]):
            yield hit[1][1:-1].decode(errors="replace")


def locate(name, places):
    for place in places:
        candidate = Path(os.path.normpath(os.path.join(place, name)))
        if candidate.is_file():
            return candidate
    return None


DIRECTIVE = re.compile(rb"\x60(ifdef|ifndef|elsif|else|endif|define|undef|undefineall|include)\b[ \t]*"
                       rb'("[^"\n]*"|[A-Za-z_$][\w$]*)?')


def active(files, incdirs, defines, shared):
    """Text that survives conditional compilation, per file.

    The guard judges only this text. A `force` in a simulation-only branch is
    not part of the design. `shared` carries macros from one source file to
    the next, as read_verilog does and separate compilation units do not."""
    result, known = {}, set()

    def walk(path, depth):
        source = Path(path).read_bytes()
        # Blank comments with equal length, but keep strings and directives.
        clean = STRINGS.sub(lambda m: m[0] if m[1] else re.sub(rb"[^\n]", b" ", m[0]), source)
        kept, stack, last = [], [], 0
        def live():
            return all(s[0] for s in stack)
        for m in DIRECTIVE.finditer(clean):
            if live():
                kept.append(source[last:m.start()])
            last = m.end()
            kind, name = m[1].decode(), (m[2] or b"").decode(errors="replace")
            if kind in ("ifdef", "ifndef"):
                on = (name in known) == (kind == "ifdef")
                stack.append([on, on])
            elif kind == "elsif" and stack:
                on = not stack[-1][1] and name in known
                stack[-1] = [on, stack[-1][1] or on]
            elif kind == "else" and stack:
                stack[-1] = [not stack[-1][1], True]
            elif kind == "endif" and stack:
                stack.pop()
            elif live():
                kept.append(m[0])
                if kind == "define":
                    known.add(name)
                elif kind == "undef":
                    known.discard(name)
                elif kind == "undefineall":
                    known.clear()
                elif kind == "include" and name.startswith('"') and depth < 40:
                    target = locate(name[1:-1], [str(Path(path).parent), *incdirs])
                    if target is not None:
                        walk(str(target), depth + 1)
        if live():
            kept.append(source[last:])
        result[path] = result.get(path, b"") + b"\n".join(kept)

    base = {"SYNTHESIS", "YOSYS", *defines}
    for f in files:
        if not shared or not known:
            known.clear()
            known |= base
        walk(str(Path(f)), 0)
    return result


def dependencies(files, incdirs, digest):
    """Transitive includes and data files whose whole name is a string in the text.

    The operand of $readmem can be a parameter, so every string that names a file counts.
    A name that the source puts together is only known after elaboration, see `opened`.

    A missing include can sit in an inactive branch. It is reported here and
    the elaborator decides, since an active missing include is always fatal."""
    pending = [Path(f) for f in files]
    homes = list(dict.fromkeys(str(p.parent) for p in pending))
    seen, found, missing = {str(f) for f in pending}, [], []
    while pending:
        path = pending.pop()
        source = path.read_bytes()
        here = str(path.parent)
        for name in literals(source, rb"\x60include"):
            target = locate(name, [here, *incdirs])
            if target is None:
                missing.append(dict(name=name, included_from=str(path)))
            elif str(target) not in seen:
                seen.add(str(target))
                pending.append(target)
                found.append(dict(path=simple(target), kind="include",
                                  sha256=digest(target.read_bytes())))
        images = set(literals(source, rb"\$readmem[bh]\s*\("))
        for hit in STRINGS.finditer(source):
            name = hit[1][1:-1].decode(errors="replace") if hit[1] else ""
            if name not in images and not NAME.fullmatch(name):
                continue
            target = locate(name, [".", here, *homes])
            if target is not None and str(target) not in seen:
                seen.add(str(target))
                found.append(dict(path=simple(target), kind="data", literal=name,
                                  sha256=digest(target.read_bytes())))
    return sorted(found, key=lambda r: r["path"]), missing


def opened(makefile):
    """The files that Yosys read, from the list that its option -E writes. It has memory images of any name."""
    return makefile.replace("\\\n", " ").partition(":")[2].split()
