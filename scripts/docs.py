#!/usr/bin/env python3
"""Run the commands of a Markdown document and compare their output with the document.

    python3 scripts/docs.py docs/tutorials/1-counter.md --in /tmp/work

The document stays readable. These rules connect it to this script:

* A block marked `sh` is run by one Bash session for the whole document, in order.
* A `text` block after it lists output of that command. The lines must appear in
  this order and without gaps. A line with only `...` stands for any lines.
* A comment `<!-- file: NAME -->` before a block saves the block under that name.
* `<!-- exit: N -->` before a command says that it must end with that exit code.
* `<!-- numbers may differ -->` before such a block lets any digits stand for digits.
* `<!-- shown -->` before a block means that nothing is done with it. The script lists these.

`--section TITLE` runs only the blocks below that heading, and may be repeated.
`--replace 'OLD=>NEW'` changes a block, for example to install a local file in place
of a published one. OLD must occur, and the script prints each change."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys
import tempfile


@dataclass
class Block:
    line: int
    language: str
    text: str
    notes: dict
    sections: tuple


def blocks(text):
    """Every fenced block, with the comments right before it and the headings above it."""
    found, notes, titles, fence = [], {}, {}, None
    for n, line in enumerate(text.splitlines(), 1):
        if fence is not None:
            if line.strip() == "```":
                found.append(Block(fence[0], fence[1], "\n".join(body) + "\n", notes, tuple(titles.values())))
                fence, notes = None, {}
            else:
                body.append(line)
            continue
        if m := re.fullmatch(r"```(\S*)", line.strip()):
            fence, body = (n, m[1]), []
        elif m := re.fullmatch(r"<!-- (file|exit|shown|numbers may differ)(?:: (.*))? -->", line.strip()):
            notes[m[1]] = m[2] or ""
        elif m := re.match(r"(#+) (.*)", line):
            titles = {k: v for k, v in titles.items() if k < len(m[1])} | {len(m[1]): m[2].strip()}
        elif line.strip() and notes:
            raise SystemExit(f"line {n}: {', '.join(notes)} must stand right before a block")
    if fence is not None:
        raise SystemExit(f"line {fence[0]}: the block does not end")
    return found


def matches(expected, output, loose=False):
    """None if the expected lines occur in the output, else the first line that does not."""
    plain = lambda x: re.sub(r"\d+", "0", x.strip()) if loose else x.strip()
    want = [plain(x) for x in expected.strip().splitlines()]
    got = [plain(x) for x in output.splitlines()]
    parts, part = [], []
    for line in want:
        if line == "...":
            parts.append(part)
            part = []
        else:
            part.append(line)
    at = 0
    for part in [p for p in [*parts, part] if p]:
        while got[at:at+len(part)] != part:
            at += 1
            if at + len(part) > len(got):
                return next((x for x in part if x not in got), part[0])
        at += len(part)
    return None


def plan(found, name):
    """Pair each command with its expected output, and refuse a block without a role."""
    steps = []
    for b in found:
        where = f"{name}:{b.line}"
        if "shown" in b.notes:
            steps.append(("shown", b, None))
        elif "file" in b.notes:
            steps.append(("file", b, None))
        elif b.language == "sh":
            steps.append(("run", b, []))
        elif b.language == "text" and steps and steps[-1][0] == "run":
            steps[-1][2].append(b)
        else:
            raise SystemExit(f"{where}: a block marked {b.language or 'nothing'} is neither run nor saved nor marked as shown")
    return steps


class Shell:
    """One Bash session, so that a later block sees the variables of an earlier one."""
    def __init__(self, folder):
        self.folder, self.state = folder, Path(tempfile.mkdtemp())/"state"

    def run(self, text, timeout):
        restore = f". {self.state}; cd \"$DOCS_PWD\"\n" if self.state.exists() else ""
        save = f"DOCS_CODE=$?; DOCS_PWD=$PWD; export DOCS_PWD; export -p > {self.state}; exit $DOCS_CODE"
        script = f"{restore}trap '{save}' EXIT\nset -eo pipefail\n{text}"
        p = subprocess.run(["bash", "-c", script], cwd=self.folder, text=True, stdin=subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        return p.returncode, p.stdout


def perform(path, folder, sections=(), replace=(), timeout=1500, say=print):
    found = blocks(path.read_text())
    if sections:
        for s in sections:
            if not any(s in b.sections for b in found):
                raise SystemExit(f"{path}: no block below a heading {s!r}")
        found = [b for b in found if set(sections) & set(b.sections)]
    steps, used, shell = plan(found, path.name), set(), Shell(folder)
    count = dict(run=0, compared=0, file=0, shown=0)
    for kind, b, outputs in steps:
        count[kind] += 1
        where, text = f"{path}:{b.line}", b.text
        if kind == "shown":
            say(f"--- {where} is only shown")
            continue
        for old, new in replace:
            if old in text:
                used.add(old)
                text = text.replace(old, new)
                say(f"--- {where}: {old} became {new}")
        if kind == "file":
            target = folder/b.notes["file"]
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)
            say(f"--- {where} saved as {b.notes['file']}")
            continue
        say(f"--- {where}\n{text.rstrip()}")
        code, output = shell.run(text, timeout)
        say(output.rstrip())
        if code != int(b.notes.get("exit", 0)):
            raise SystemExit(f"{where}: exit code {code} and not {b.notes.get('exit', 0)}")
        for expected in outputs:
            count["compared"] += 1
            missing = matches(expected.text, output, "numbers may differ" in expected.notes)
            if missing is not None:
                raise SystemExit(f"{path}:{expected.line}: the output does not have this line in its place{' (each number is shown as 0)' if 'numbers may differ' in expected.notes else ''}:\n  {missing}")
    if unused := [old for old, _ in replace if old not in used]:
        raise SystemExit(f"{path}: nothing to replace for {', '.join(unused)}")
    say(f"=== {path}: {count['run']} commands run, {count['compared']} outputs compared, "
        f"{count['file']} files saved, {count['shown']} blocks only shown")
    return count


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("documents", nargs="+", type=Path)
    p.add_argument("--in", dest="folder", type=Path, help="directory to work in, by default a new one for each document")
    p.add_argument("--section", action="append", default=[])
    p.add_argument("--replace", action="append", default=[], metavar="OLD=>NEW")
    p.add_argument("--timeout", type=int, default=1500, help="seconds for one block")
    args = p.parse_args()
    replace = [x.split("=>", 1) for x in args.replace]
    for path in args.documents:
        if args.folder:
            args.folder.mkdir(parents=True, exist_ok=True)
            perform(path, args.folder.resolve(), args.section, replace, args.timeout)
        else:
            with tempfile.TemporaryDirectory() as tmp:
                perform(path, Path(tmp), args.section, replace, args.timeout)
        sys.stdout.flush()


if __name__ == "__main__":
    main()
