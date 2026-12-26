"""Index public RTL, sample modules and assign whole author families to a split.

  python3 -m bench.corpus fetch  --root DIR     clone the pinned revisions
  python3 -m bench.corpus index  --root DIR     write the module manifest
  python3 -m bench.corpus pin    --root DIR     record revisions and the split

The split is by family, since one author's projects share style and code.
Families that anyone inspected while developing the translator can only be in
the development set. Later milestones add families of their own.

The newest held-out set is sealed: its designs stay unread and its results are
reduced to totals. fetch and index leave it out unless --sealed is given."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import zlib

HERE = Path(__file__).parent
PROJECTS = HERE / "projects.json"
# The translator under test. Another commit of it can run with this harness on the same designs.
TOOL = Path(os.environ.get("V2L_TOOL") or HERE.parent).resolve()
SALT = "v2l-bench-2:"
CAP = 25
RTL = (".v", ".sv", ".vh", ".svh")
# The module lists frozen together at each milestone.
MILESTONES = {"manifest_sha256": ("development", "heldout"), "manifest_2_sha256": ("heldout-2",),
              "manifest_3_sha256": ("development-2", "heldout-3"), "manifest_4_sha256": ("heldout-4",)}
SPLITS = [s for splits in MILESTONES.values() for s in splits]
SEALED = ("heldout-4",)     # Totals only. The earlier held-out sets are retired and open.
LATEST = "heldout-4"
# The families of these spent sets are split again. One half may be opened. Of the other half only totals
# are read, so that it rehearses the next held-out score.
RETIRED = ("heldout", "heldout-2", "heldout-3")
SKIP_DIR = re.compile(
    r"(^|/)(tb|tbs|test|tests|testbench|testbenches|sim|simulation|bench|benches|formal|dv|verif|"
    r"verification|syn|synth|example|examples|testing|bsg_test|vendor|third_party|fpga|boards?|cover|"
    r"cosim|check|docs?|uvm|scripts|_[a-z]\w*)(/|$)", re.I)
SKIP_FILE = re.compile(r"(^tb_|_tb\.|_test\.|test_|testbench|_bench|_formal|_sva|_bind|_cov\b)", re.I)
MODULE = re.compile(r"\bmodule\s+(?:automatic\s+|static\s+)?([A-Za-z_]\w*)(.*?)\bendmodule\b", re.S)
TOKEN = re.compile(r"\w+|[^\w\s]")
NOISE = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\\n]|\\.)*"', re.S)
USE = re.compile(r"\b([A-Za-z_]\w*)\s*(?:#\s*\(|[A-Za-z_]\w*\s*(?:\[[^\]]*\]\s*)?\(|\.\w+\s+\w+)")


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def folder(repo):
    return repo.replace("/", "__")


def half(design):
    """The half of the retired sets that a design belongs to, by its family."""
    return "check" if int(sha("half:" + design["family"])[:8], 16) % 2 else "tune"


def common(a, b):
    return len(os.path.commonprefix([a, b]))


def key_of(module):
    return sha(re.sub(r"\s+", "", module))[:16]


def scan(root, repo, seen):
    """Return this project's modules, each with the files needed to compile it."""
    base = root / folder(repo)
    text, defs, packages, found = {}, {}, {}, []
    for path in sorted(base.rglob("*")):
        if path.suffix not in RTL or not path.is_file() or path.is_symlink():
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
            key = key_of(m[0])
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
    for p in sorted(projects, key=lambda p: (SPLITS.index(p.get("split") or "development"), p["repo"])):
        seen.update(p.get("near_copies", ()))
        _, found = scan(root, p["repo"], seen)
        rows += [dict(r, split=p.get("split"), family=p["family"]) for r in found]
    return rows


def manifests(rows):
    """Hashes of the module lists. Each milestone keeps its own, so old ones stay fixed."""
    return {key: sha(json.dumps([(r["id"], r["file"], r["split"]) for r in rows if r["split"] in splits]))
            for key, splits in MILESTONES.items()}


def fetch(root, p, slim):
    """Clone one pinned revision. A slim copy drops the history and what no RTL tool reads."""
    where = root / folder(p["repo"])
    if where.exists():
        return
    subprocess.run(["git", "init", "-q", where], check=True)
    git = ["git", "-C", where]
    subprocess.run([*git, "fetch", "-q", "--depth", "1", f"https://github.com/{p['repo']}", p["commit"]], check=True)
    subprocess.run([*git, "checkout", "-q", "FETCH_HEAD"], check=True)
    if slim:
        shutil.rmtree(where / ".git")
        for path in where.rglob("*"):
            if path.is_file() and not path.is_symlink() and path.suffix not in RTL:
                with path.open("rb") as f:
                    if b"\0" in f.read(8192) or path.stat().st_size > 4 << 20:
                        path.unlink()


def prints(module):
    """A sample of the runs of eight tokens in a module, to recognize an edited copy."""
    tokens = TOKEN.findall(module)
    runs = {zlib.crc32(" ".join(tokens[i:i+8]).encode()) for i in range(len(tokens)-7)}
    return {r for r in runs if r % 4 == 0}


def modules(root, repo):
    """All modules of a project, tests and vendored folders included, without comments."""
    for path in sorted((root / folder(repo)).rglob("*")):
        if path.suffix in (".v", ".sv") and path.is_file() and not path.is_symlink():
            yield from (m[0] for m in MODULE.finditer(NOISE.sub(" ", path.read_text(errors="replace"))))


def near_copies(root, projects, new):
    """Modules of new projects that mostly repeat a module of another family, and all module keys.

    A module is a copy if half of its sampled token runs occur in one earlier module. Earlier are
    all projects of older milestones, and new ones that come first by name."""
    texts = {p["repo"]: {key_of(m): prints(m) for m in modules(root, p["repo"])} for p in new}
    wanted = set().union(*(f for own in texts.values() for f in own.values()))
    where, family, found = defaultdict(list), [], defaultdict(set)
    def learn(name, fingerprint):
        for r in fingerprint & wanted:
            where[r].append(len(family))
        family.append(name)
    for p in projects:
        if p not in new:
            for m in modules(root, p["repo"]):
                learn(p["family"], prints(m))
    for p in sorted(new, key=lambda p: p["repo"]):
        for key, fingerprint in texts[p["repo"]].items():
            hits = Counter(i for r in fingerprint for i in where[r] if family[i] != p["family"])
            if len(fingerprint) >= 6 and hits and 2*max(hits.values()) >= len(fingerprint):
                found[p["repo"]].add(key)
        for fingerprint in texts[p["repo"]].values():
            learn(p["family"], fingerprint)
    return found, texts


def assign(root, data):
    """Hold out all new families. Projects that yield no module or are mostly copied leave the list."""
    new = [p for p in data["projects"] if "split" not in p]
    known = {p["family"] for p in data["projects"] if "split" in p}
    if any(p["family"] in known for p in new):
        raise SystemExit("a new project belongs to a family that already has a split")
    found, texts = near_copies(root, data["projects"], new)
    for p in new:
        p["split"] = LATEST
        own, copied = len(texts[p["repo"]]), len(found[p["repo"]])
        if 2*copied > own or not own:
            print("dropped", p["repo"], f"{copied} of {own} modules are copies")
            data["projects"].remove(p)
        elif copied:
            p["near_copies"] = sorted(found[p["repo"]])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=["fetch", "index", "pin"])
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--out", type=Path, default=Path("build/bench/corpus.json"))
    parser.add_argument("--sealed", action="store_true",
                        help="include the sealed held-out set, which only the scoring job reads")
    parser.add_argument("--slim", action="store_true", help="fetch: drop the history, binary files and large data")
    parser.add_argument("--keep", choices=[*SPLITS, "retired"], metavar="SPLIT",
                        help="index: then delete the projects of all other splits below --root, to save space in CI")
    args = parser.parse_args()
    data = json.loads(PROJECTS.read_text())
    sealed = args.sealed or args.command == "pin"
    projects = [p for p in data["projects"] if sealed or p.get("split") not in SEALED]
    if args.command == "fetch":
        args.root.mkdir(parents=True, exist_ok=True)
        with ThreadPoolExecutor(4) as pool:
            list(pool.map(lambda p: fetch(args.root, p, args.slim), projects))
        return
    if args.command == "pin":
        for p in data["projects"]:
            if "commit" in p:
                continue
            p["commit"] = subprocess.check_output(["git", "-C", args.root / folder(p["repo"]), "rev-parse", "HEAD"], text=True).strip()
        assign(args.root, data)
        projects = data["projects"]
    rows = index(args.root, projects)
    if args.command == "pin":
        for key, value in manifests(rows).items():
            if data.setdefault(key, value) != value:
                raise SystemExit("new projects must not change an earlier milestone")
        used = {r["repo"] for r in rows}
        data["projects"] = [p for p in data["projects"] if p["repo"] in used or p["split"] != LATEST]
        PROJECTS.write_text(json.dumps(data, indent=1) + "\n")
    else:
        keys = [k for k, splits in MILESTONES.items() if sealed or not set(splits) & set(SEALED)]
        if any(data[k] != manifests(rows)[k] for k in keys):
            raise SystemExit("the indexed modules differ from the frozen manifest")
        print("verified", *keys)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(rows, indent=1) + "\n")
    if args.keep:
        for p in projects:
            if p["split"] not in (RETIRED if args.keep == "retired" else (args.keep,)):
                shutil.rmtree(args.root / folder(p["repo"]))
    for split in SPLITS:
        part = [r for r in rows if r["split"] == split]
        print(split, len(part), "modules", len({r["repo"] for r in part}), "projects", len({r["family"] for r in part}), "families")


if __name__ == "__main__":
    main()
