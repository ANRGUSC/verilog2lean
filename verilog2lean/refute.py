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


def solver():
    path = os.environ.get("CADICAL")
    if path:
        return path
    lean = shutil.which("lean")
    if lean:
        done = subprocess.run([lean, "--print-prefix"], text=True, stdout=subprocess.PIPE)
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


def dimacs(clauses, variables):
    """Constant literals disappear. A true clause stays in place, so numbers match."""
    lines = [f"p cnf {max(variables-SPARE, 1)} {len(clauses)}"]
    for c in clauses:
        if 65 in c:
            lines.append("1 -1 0")
        else:
            lines.append(" ".join([str(SPARE - (l >> 1) if l & 1 else (l >> 1) - SPARE) for l in c if l != 64] + ["0"]))
    return "\n".join(lines) + "\n"


class Limit(Exception):
    """The solver gave no answer in time."""


def solve(clauses, variables, seconds=20, proof=False):
    """A model as a list of truth values, or None (with proof steps) if there is none."""
    global _solver
    _solver = _solver or solver()
    with tempfile.TemporaryDirectory() as tmp:
        cnf, lrat = Path(tmp)/"p.cnf", Path(tmp)/"p.lrat"
        cnf.write_text(dimacs(clauses, variables))
        command = [_solver, "-q", "-t", str(max(1, int(seconds))), str(cnf)]
        if proof:
            command += [str(lrat), "--lrat", "--no-binary"]
        done = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if done.returncode == 10:
            model = [False]*(variables+1)
            for line in done.stdout.splitlines():
                if line.startswith("v"):
                    for x in line.split()[1:]:
                        if x[0] != "-" and x != "0":
                            model[int(x)+SPARE] = True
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
        # The empty clause can be part of the input.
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


def lean_steps(steps, variables, cnf, chunk=4000):
    """A Verilog2Lean.Refute.Steps term. Fields of about `chunk` bits share a numeral."""
    total, hints = len(cnf) + len(steps), replay(steps, cnf)
    longest = max((max(len(c), len(h)) for c, h in steps), default=0)
    width = max(2*variables+2, total+1, longest+2).bit_length()
    def rows(parts):
        out, now = [], []
        for part in parts:
            now += part
            if len(now)*width > chunk:
                out.append(stream(now, width))
                now = []
        if now:
            out.append(stream(now, width))
        return "[" + ",\n    ".join(out) + "]"
    left = rows([len(c)+1, *c] for c, _ in steps)
    right = rows([n, *fields] for n, fields in hints)
    return f"⟨{width}, {total.bit_length()},\n   {left},\n   {right}⟩"
