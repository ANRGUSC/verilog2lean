#!/usr/bin/env python3
"""Check that every file names the same version, and with --final that nothing is left to fill in.

    python3 scripts/release_check.py            # on every commit
    python3 scripts/release_check.py --final    # before a release, see docs/releasing.md"""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
PENDING = "PENDING("        # Marks text that waits for something, as in PENDING(V2).


def found(root, name, pattern):
    """Every match in a file as (place, text)."""
    text = (root/name).read_text()
    return [(f"{name}:{text.count(chr(10), 0, m.start())+1}", m[1]) for m in re.finditer(pattern, text, re.M)]


def differences(root=ROOT):
    """Places where a version differs from lakefile.toml, lean-toolchain or pyproject.toml."""
    version = tomllib.loads((root/"lakefile.toml").read_text())["version"]
    lean = (root/"lean-toolchain").read_text().strip().rsplit(":v", 1)[1]
    project = tomllib.loads((root/"pyproject.toml").read_text())["project"]
    slang = project["optional-dependencies"]["slang"][0]
    wrong = []

    def same(rows, wanted, what):
        if not rows:
            wrong.append(f"no {what} found, expected {wanted}")
        wrong.extend(f"{place}: {what} {got}, expected {wanted}" for place, got in rows if got != wanted)

    same([("pyproject.toml", project["version"])], version, "version")
    same(found(root, "CITATION.cff", r"^version: \"?([^\"\s]+)"), version, "version")
    same(found(root, "CHANGELOG.md", r"^## (\d\S*)")[:1], version, "version")
    same([("docs/release-notes", ", ".join(p.stem for p in (root/"docs/release-notes").glob(f"{version}.md")))], version, "release notes")
    same(found(root, "docs/install.md", r"(?:download/v|verilog2lean-|rev = \"v|[Vv]ersion )(\d+\.\d+\.\d+)(?=[/\"\s-])"), version, "version")
    same(found(root, "docs/install.md", r"(?:lean4:v|Lean )(\d+\.\d+\.\d+)"), lean, "Lean version")
    for path in sorted((root/".github/workflows").glob("*.yml")):
        rows = found(root, path.relative_to(root).as_posix(), r"(yowasp-yosys==\S+?)(?=[\s'\"]|$)")
        if rows:
            same(rows, slang, "slang front end")
    return version, wrong


def pending(root=ROOT):
    """Places that still wait for something."""
    listed = subprocess.run(["git", "ls-files"], cwd=root, capture_output=True, text=True, check=True).stdout.split("\n")
    names = [n for n in listed if n and not n.startswith("tests/") and n not in ("scripts/release_check.py", "docs/releasing.md")]
    rows = []
    for name in names:
        try:
            lines = (root/name).read_text().splitlines()
        except (UnicodeDecodeError, OSError):
            continue
        rows += [f"{name}:{n}: {line.strip()[:120]}" for n, line in enumerate(lines, 1) if PENDING in line]
    return rows + [f"{place}: {got}" for place, got in found(root, "CHANGELOG.md", r"^## (.*unreleased.*)$")]


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--final", action="store_true", help="also fail if something is left to fill in")
    p.add_argument("--tag", help="the tag of the release, which must be v and the version")
    args = p.parse_args()
    version, wrong = differences()
    if args.tag and args.tag != "v" + version:
        wrong.append(f"the tag is {args.tag}, expected v{version}")
    left = pending()
    print("\n".join(wrong) or f"Every file names version {version}")
    if left:
        print(f"{len(left)} places wait for something:\n  " + "\n  ".join(left))
    sys.exit(1 if wrong or args.final and left else 0)


if __name__ == "__main__":
    main()
