"""Index public RTL, sample modules and assign whole author families to a split.

  python3 -m bench.corpus fetch  --root DIR     clone the pinned revisions
  python3 -m bench.corpus index  --root DIR     write the module manifest
  python3 -m bench.corpus pin    --root DIR     record revisions and the split

The split is by family, since one author's projects share style and code.
Families that anyone inspected while developing the translator can only be in
the development set. The rest are ordered by a salted hash, and are held out
until they supply a fifth of the sample."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).parent
PROJECTS = HERE / "projects.json"
SALT = "v2l-bench-2:"
CAP = 25
SKIP_DIR = re.compile(
    r"(^|/)(tb|tbs|test|tests|testbench|testbenches|sim|simulation|bench|benches|formal|dv|verif|"
    r"verification|syn|synth|example|examples|testing|bsg_test|vendor|third_party|fpga|boards?|cover|"
    r"cosim|check|docs?|uvm|scripts|_[a-z]\w*)(/|$)", re.I)
SKIP_FILE = re.compile(r"(^tb_|_tb\.|_test\.|test_|testbench|_bench|_formal|_sva|_bind|_cov\b)", re.I)
MODULE = re.compile(r"\bmodule\s+(?:automatic\s+|static\s+)?([A-Za-z_]\w*)(.*?)\bendmodule\b", re.S)
NOISE = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\\n]|\\.)*"', re.S)
USE = re.compile(r"\b([A-Za-z_]\w*)\s*(?:#\s*\(|[A-Za-z_]\w*\s*(?:\[[^\]]*\]\s*)?\(|\.\w+\s+\w+)")


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def folder(repo):
    return repo.replace("/", "__")


def common(a, b):
    return len(os.path.commonprefix([a, b]))


def scan(root, repo, seen):
    """Return this project's modules, each with the files needed to compile it."""
    base = root / folder(repo)
    text, defs, packages, found = {}, {}, {}, []
    for path in sorted(base.rglob("*")):
        if path.suffix not in (".v", ".sv", ".vh", ".svh") or not path.is_file() or path.is_symlink():
            continue
        rel = str(path.relative_to(root))
        inner = rel.split("/", 1)[1]
        body = text[rel] = NOISE.sub(" ", path.read_text(errors="replace"))
        test = bool(SKIP_DIR.search(os.path.dirname(inner)) or SKIP_FILE.search(path.name))
        for m in MODULE.finditer(body):
            defs.setdefault(m[1], []).append((test, rel))
            if test or path.suffix not in (".v", ".sv") or not re.fullmatch(r"[\w./+@-]+", rel):
                continue
            if re.search(r"\$(finish|stop|dumpvars|fopen|random|urandom)\b", m[2]):
                continue
            key = sha(re.sub(r"\s+", "", m[0]))
            if key not in seen:
                seen.add(key)
                found.append((m[1], rel, m[0].count("\n") + 1))
        for m in re.finditer(r"\bpackage\s+(?:automatic\s+)?(\w+)\s*;", body):
            packages.setdefault(m[1], []).append((test, rel))
        for m in re.finditer(r"\binterface\s+(?:automatic\s+)?(\w+)\s*[#(;]", body):
            defs.setdefault(m[1], []).append((test, rel))
    # Include roots may hold only subdirectories, as in include/common_cells/x.svh.
    folders = sorted({str(d) for r in text for d in Path(r).parents if str(d) != "."})
    includes = {r: set(re.findall(r'`include\s+"([^"]+)"', (root / r).read_text(errors="replace"))) for r in text}

    def nearest(options, here):
        return min(options, key=lambda x: (x[0], -common(x[1], here), len(x[1]), x[1]))[1]

    def closure(start):
        order, done = [], set()
        def visit(rel):
            if rel in done:
                return
            done.add(rel)
            body = text[rel]
            local = {m[1] for m in MODULE.finditer(body)}
            for name in sorted(set(re.findall(r"\b(\w+)::", body))):
                if name in packages:
                    visit(nearest(packages[name], rel))
            for name in sorted(set(USE.findall(body))):
                if name in defs and name not in local:
                    visit(nearest(defs[name], rel))
            order.append(rel)
        visit(start)
        return order

    found.sort(key=lambda x: sha(SALT + repo + x[0] + x[1]))
    rows = []
    for top, rel, lines in found[:CAP]:
        files = closure(rel)
        needed, queue = [], [n for f in files for n in includes[f]]
        while queue:
            name = queue.pop()
            for d in folders:
                target = os.path.normpath(os.path.join(d, name))
                if target in text and d not in needed:
                    needed.append(d)
                    queue += includes[target] if len(needed) < 200 else []
        needed.sort(key=lambda d: (-common(d, rel), d))
        rows.append(dict(id=f"{repo}:{top}", repo=repo, top=top, file=rel, lines=lines, files=files,
                         incdirs=needed[:40]))
    return len(found), rows


def index(root, projects):
    seen, rows = set(), []
    # Development first: a file copied between families never tests generality.
    order = ["development", "heldout", "heldout-2"]
    for p in sorted(projects, key=lambda p: (order.index(p.get("split") or "development"), p["repo"])):
        _, found = scan(root, p["repo"], seen)
        rows += [dict(r, split=p.get("split"), family=p["family"]) for r in found]
    return rows


def manifest(rows, later=False):
    """Hash of the module list. Each milestone keeps its own, so old ones stay fixed."""
    return sha(json.dumps([(r["id"], r["file"], r["split"]) for r in rows if (r["split"] == "heldout-2") == later]))


def assign(root, data):
    projects = data["projects"]
    counts = {}
    seen = set()
    for p in projects:
        counts[p["repo"]] = len(scan(root, p["repo"], seen)[1])
    projects = [p for p in projects if "split" not in p]
    if not projects:
        return
    fresh = sorted({p["family"] for p in projects if not p["inspected"]}
                   - {p["family"] for p in projects if p["inspected"]}, key=lambda f: sha(SALT + f))
    total, held, chosen = sum(counts.values()), 0, set()
    for family in fresh:
        if held >= total / 5:
            break
        chosen.add(family)
        held += sum(counts[p["repo"]] for p in projects if p["family"] == family)
    for p in projects:
        p["split"] = "heldout" if p["family"] in chosen else "development"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=["fetch", "index", "pin"])
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--out", type=Path, default=Path("build/bench/corpus.json"))
    args = parser.parse_args()
    data = json.loads(PROJECTS.read_text())
    if args.command == "fetch":
        args.root.mkdir(parents=True, exist_ok=True)
        for p in data["projects"]:
            where = args.root / folder(p["repo"])
            if not where.exists():
                subprocess.run(["git", "init", "-q", where], check=True)
                git = ["git", "-C", where]
                subprocess.run([*git, "fetch", "-q", "--depth", "1", f"https://github.com/{p['repo']}", p["commit"]], check=True)
                subprocess.run([*git, "checkout", "-q", "FETCH_HEAD"], check=True)
        return
    if args.command == "pin":
        for p in data["projects"]:
            if "commit" in p:
                continue
            p["commit"] = subprocess.check_output(["git", "-C", args.root / folder(p["repo"]), "rev-parse", "HEAD"], text=True).strip()
        assign(args.root, data)
    rows = index(args.root, data["projects"])
    if args.command == "pin":
        if data.get("manifest_sha256", manifest(rows)) != manifest(rows):
            raise SystemExit("new projects must not change the first milestone")
        data["manifest_sha256"] = manifest(rows)
        data["manifest_2_sha256"] = manifest(rows, True)
        PROJECTS.write_text(json.dumps(data, indent=1) + "\n")
    elif (data["manifest_sha256"], data["manifest_2_sha256"]) != (manifest(rows), manifest(rows, True)):
        raise SystemExit("the indexed modules differ from the frozen manifest")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(rows, indent=1) + "\n")
    for split in ("development", "heldout", "heldout-2"):
        part = [r for r in rows if r["split"] == split]
        print(split, len(part), "modules", len({r["repo"] for r in part}), "projects", len({r["family"] for r in part}), "families")


if __name__ == "__main__":
    main()
