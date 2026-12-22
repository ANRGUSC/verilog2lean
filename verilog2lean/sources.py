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


def dependencies(files, incdirs, digest):
    """Transitive includes, literal memory images and other named data files.

    A missing include can sit in an inactive branch. It is reported here and
    the elaborator decides, since an active missing include is always fatal."""
    pending = [Path(f) for f in files]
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
        # Covers parameters that carry the name of a memory image.
        for hit in STRINGS.finditer(source):
            name = hit[1][1:-1].decode(errors="replace") if hit[1] else ""
            if not re.fullmatch(r"[\w./+-]+\.(?:hex|mem|bin|dat|data|txt|vmem|vh|init)", name):
                continue
            target = locate(name, [".", here])
            if target is not None and str(target) not in seen:
                seen.add(str(target))
                found.append(dict(path=simple(target), kind="data", literal=name,
                                  sha256=digest(target.read_bytes())))
    return sorted(found, key=lambda r: r["path"]), missing
