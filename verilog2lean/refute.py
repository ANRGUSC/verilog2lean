"""Run a SAT solver and turn its proof into the steps that Lean checks.

CaDiCaL comes with Lean. Its LRAT proof lists, for each derived clause, the
clauses that propagate to a conflict. Only the steps behind the empty clause
are kept. Verilog2Lean/Refute.lean replays them in the kernel."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from .expr import Unsupported
from .library import toolchain_environment


def solver():
    path = os.environ.get("CADICAL")
    if path:
        return path
    lean = shutil.which("lean")
    if lean:
        done = subprocess.run([lean, "--print-prefix"], text=True, env=toolchain_environment(), stdout=subprocess.PIPE)
        local = Path(done.stdout.strip())/"bin"/"cadical"
        if local.exists():
            return str(local)
    found = shutil.which("cadical")
    if not found:
        raise Unsupported("no SAT solver: CaDiCaL ships with Lean, or set CADICAL")
    return found


_solver = None


# Literals 64 and 65 are false and true. Lower numbers are not in use.
SPARE = 32


_said = ["", "", ""]


def lines(clauses):
    """The clauses in the solver's format. Constant literals disappear. A true clause stays in
    place, so numbers match."""
    top = max((max(c) for c in clauses if c), default=0)
    while len(_said) <= top:        # The text of each literal, made once.
        l = len(_said)
        _said.append("" if l == 64 else f"{SPARE - (l >> 1)} " if l & 1 else f"{(l >> 1) - SPARE} ")
    said = _said.__getitem__
    return "".join(["1 -1 0\n" if 65 in c else "".join(map(said, c)) + "0\n" for c in clauses])


class Clauses(list):
    """Clauses for many questions. Their text is made once, and extended with the list."""
    def __init__(self, items=()):
        super().__init__(items)
        self.done, self.texts = 0, []

    def text(self):
        if self.done < len(self):
            self.texts.append(lines(self[self.done:]))
            self.done = len(self)
        return self.texts


class Limit(Exception):
    """The solver gave no answer in time."""


def folder():
    """Files of the solver stay in memory where the system allows it."""
    return "/dev/shm" if os.access("/dev/shm", os.W_OK) and shutil.disk_usage("/dev/shm").free > 1 << 30 else None


def solve(clauses, seconds=20, proof=False, variables=None, more=()):
    """A model as a list of truth values (or by variable, if their numbers are large), or None (with proof steps) if there is none.
    `more` has further clauses, for one question about a fixed list."""
    global _solver
    _solver = _solver or solver()
    fixed = clauses if type(clauses) is Clauses else Clauses(clauses)
    for k, c in enumerate([*([] if type(clauses) is Clauses else fixed), *more]):
        if all(l == 64 for l in c):
            return None, [([], [k])] if proof else None
    if variables is None:
        variables = max((l >> 1 for c in clauses for l in c), default=SPARE)
        if variables > 1 << 20:     # Few of so many numbers are in use. The solver gets the others without gaps.
            names = sorted({l >> 1 for c in clauses for l in c if l > 65})
            short = {v: n for n, v in enumerate(names, SPARE+1)}
            put = lambda l: l if l <= 65 else 2*short[l >> 1] + (l & 1)
            model, steps = solve([[put(l) for l in c] for c in clauses], seconds, proof, len(names)+SPARE)
            back = lambda l: l if l <= 65 else 2*names[(l >> 1) - SPARE - 1] + (l & 1)
            return model and {v: model[n] for v, n in short.items()}, steps and [([back(l) for l in c], hints) for c, hints in steps]
    with tempfile.TemporaryDirectory(dir=folder()) as tmp:
        cnf, lrat = Path(tmp)/"p.cnf", Path(tmp)/"p.lrat"
        with cnf.open("w") as f:
            f.write(f"p cnf {max(variables-SPARE, 1)} {len(fixed)+len(more)}\n")
            f.writelines(fixed.text())
            f.write(lines(more))
        command = [_solver, "-q", "-t", str(max(1, int(seconds))), str(cnf)]
        if proof:
            command += [str(lrat), "--lrat", "--no-binary"]
        done = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if done.returncode == 10:
            model = [False]*(variables+1)
            for line in done.stdout.splitlines():
                if line.startswith("v"):
                    for x in map(int, line[2:].split()):
                        if x > 0:
                            model[x+SPARE] = True
            return model, None
        if done.returncode != 20:
            raise Limit(done.stderr.strip() or "solver limit")
        return None, trim(lrat, len(clauses)) if proof else None


def trim(path, count):
    """Steps behind the empty clause, with clause numbers from 0."""
    steps, last = {}, None
    with open(path) as f:
        for line in f:
            x = line.split()
            if x[1] == "d":
                continue
            cut = x.index("0", 1)
            clause, hints = [int(l) for l in x[1:cut]], [int(h) for h in x[cut+1:-1]]
            if any(h < 0 for h in hints):
                raise Unsupported("the solver used a step beyond unit propagation")
            steps[int(x[0])] = (clause, hints)
            if not clause:
                last = int(x[0])
                break
    if last is None:
        raise Unsupported("the solver's proof has no empty clause")
    need, todo = set(), [last]
    while todo:
        i = todo.pop()
        if i in need or i not in steps:
            continue
        need.add(i)
        todo += steps[i][1]
    order = sorted(need)
    place = {i: count+k for k, i in enumerate(order)}
    def lit(l):
        return 2*(l+SPARE) if l > 0 else 2*(SPARE-l)+1
    return [([lit(l) for l in steps[i][0]], [place.get(h, h-1) for h in steps[i][1]]) for i in order]


def stream(fields, width):
    """Fields from the least significant end, with a zero field after the last."""
    data = "".join(format(x, f"0{width}b") for x in reversed(fields))
    return hex(int(data, 2)) if data else "0"


def replay(steps, clauses):
    """Add to each hint the literal that it propagates, or 0 for the last."""
    known, out = [frozenset(c) - {64} for c in clauses], []
    for clause, hints in steps:
        false, fields = set(clause), []
        for k, h in enumerate(hints):
            rest = [l for l in known[h] if l not in false]
            fields += [h, rest[0] if rest else 0]
            if not rest:
                hints = hints[:k+1]
                break
            if len(rest) > 1:
                raise Unsupported("a step of the solver's proof does not propagate")
            false.add(rest[0] ^ 1)
        else:
            raise Unsupported("a step of the solver's proof has no conflict")
        known.append(frozenset(clause))
        out.append((len(hints), fields))
    return out


def turned(clause, k):
    """The literals from another start for each clause. Lean hashes a number by its low 64
    bits, so long clauses that begin alike would collide in the kernel's caches."""
    if len(clause) < 4:
        return clause
    k = k*7919 % len(clause)
    return clause[k:] + clause[:k]


def lean_steps(steps, cnf, chunk=4000):
    """A Verilog2Lean.Refute.Steps term. Fields of about `chunk` bits share a numeral.

    The proof gets its own short numbers for the variables that it touches."""
    base, used = len(cnf), set()
    for clause, hints in steps:
        for l in clause:
            used.add(l >> 1)
        for h in hints:
            if h < base:
                used.update(l >> 1 for l in cnf[h])
    used = sorted(used - {SPARE}) or [SPARE+1]    # The index in Lean needs one entry.
    place = {x: k+SPARE+1 for k, x in enumerate(used)}
    short = lambda l: l if l <= 65 else 2*place[l >> 1] + (l & 1) if l >> 1 in place else 65
    hints = replay([([short(l) for l in c], h) for c, h in steps], [[short(l) for l in c] for c in cnf])
    total = base + len(steps)
    longest = max((max(len(c), len(h)) for c, h in steps), default=0)
    width = max(2*(len(used)+SPARE)+2, total+1, longest+2).bit_length()
    wide = max(used, default=1).bit_length()
    def rows(parts, width):
        out, now = [], []
        for part in parts:
            now += part
            if len(now)*width > chunk:
                out.append(stream(now, width))
                now = []
        if now:
            out.append(stream(now, width))
        return "[" + ",\n    ".join(out) + "]"
    names = rows([[x] for x in used], wide)
    left = rows(([len(c)+1, *map(short, turned(c, k))] for k, (c, _) in enumerate(steps)), width)
    right = rows(([n, *fields] for n, fields in hints), width)
    return f"⟨{width}, {wide}, {max(total, len(used)+1).bit_length()},\n   {names},\n   {left},\n   {right}⟩"
