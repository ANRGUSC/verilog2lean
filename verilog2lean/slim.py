"""Leave out what a solver's proof does not use, before Lean replays it.

The solver sees all logic behind some facts. Its proof often uses little of it. A wire whose
own clauses are not used can take any value in Lean's check, and then the logic behind it
disappears. Premises without a used clause are not listed. The proof stays the same, only its
clauses and variables get new numbers. Nothing here is trusted: Lean rebuilds the clauses
from the smaller list."""
from .blast import TRUE, emit


def wires(t, out):
    """The wires that a term reads."""
    if t[0] == "input":
        out.add(t[2])
    elif t[0] != "lit":
        for x in t:
            if type(x) is tuple:
                wires(x, out)
    return out


def slim(prover, k, parts, given, goals, steps, clauses, rows):
    """Smaller (parts, numbers of the needed premises, steps, clauses), or None if nothing can go.

    `rows` is the trace of `emit` for the jobs of `parts`, the premises and the goals."""
    jobs, total = prover.jobs(parts), len(clauses)
    used = {total-1-h for _, hints in steps for h in hints if h < total}      # In the order of creation.
    marked = [False]*(total+1)
    for h in used:
        marked[h] = True
    count = [0]
    for x in marked:
        count.append(count[-1] + x)
    needed = lambda row: count[row[1]] > count[row[0]]
    at, source = {}, {}
    for n, job in enumerate(jobs):
        at[job[2], job[3]] = n
    keep, cut, todo = set(), set(), []
    def visit(term, frame):
        for i in wires(term, set()):
            todo.append((i, frame) if frame is not None else (i//k, i % k))
    first = len(jobs)
    premises = [n for n in range(len(given)) if needed(rows[first+n])]
    for n in premises:
        visit(given[n][-1], given[n][1] if given[n][0] == "at" else None)
    for f in goals:
        visit(f[-1], f[1] if f[0] == "at" else None)
    todo += [(job[3], job[2]) for n, job in enumerate(jobs) if job[0] == "wire" and needed(rows[n])]
    while todo:
        i, f = todo.pop()
        n = at[f, i]
        if n in keep or n in cut:
            continue
        job, row = jobs[n], rows[n]
        if job[0] == "wire" and not needed(row):
            own = {l >> 1 for l in row[4] if l > TRUE and row[2] <= l >> 1 < row[3]}
            if len(own) == len(row[4]):     # Its value is as good as any other.
                cut.add(n)
                continue
        keep.add(n)
        if job[0] == "wire":
            visit(job[5], job[4])
    if len(keep) + len(premises) == len(jobs) + len(given):
        return None
    small = [dict(free=[], gates=[], outputs=[], next=[]) for _ in range(k)]
    for f, p in enumerate(parts):
        q = small[f]
        q["free"] = [(i, w) for i, w in p["free"] if at[f, i] in keep]
        q["free"] += [(jobs[n][3], jobs[n][1]) for n in cut if jobs[n][2] == f]
        q["free"].sort()
        q["gates"], q["outputs"] = ([i for i in p[bank] if at[f, i] in keep] for bank in ("gates", "outputs"))
        q["next"] = [i for i in p["next"] if at[f+1, i] in keep]
    fewer, trace = prover.jobs(small), []
    after, _ = emit(k, fewer + [("given", given[n]) for n in premises] + [("goal", f) for f in goals], trace)
    # Pairs of old and new rows, for the same job or for a wire that is now free.
    pairs = [(rows[at[job[2], job[3]]], trace[n]) for n, job in enumerate(fewer)]
    pairs += [(rows[first+n], trace[len(fewer)+m]) for m, n in enumerate(premises)]
    pairs += [(rows[first+len(given)+m], trace[len(fewer)+len(premises)+m]) for m in range(len(goals))]
    literal, place, size = {64: 64, 65: 65}, {total-1: len(after)-1}, len(after)
    for old, new in pairs:
        if old[1]-old[0] == new[1]-new[0] and old[3]-old[2] == new[3]-new[2]:
            move = 2*(new[2]-old[2])
            if old[3] - old[2] < 1 << 16:
                literal.update((l, l + move) for l in range(2*old[2], 2*old[3]))
            else:       # Most of these variables occur nowhere.
                there = {l for c in clauses[total-old[1]:total-old[0]] for l in c} | set(old[4])
                literal.update((x, x + move) for l in there if old[2] <= l >> 1 < old[3] for x in (l, l ^ 1))
            for c in range(new[1]-new[0]):
                place[old[0]+c] = new[0]+c
        else:
            for a, b in zip(old[4], new[4]):
                literal[a], literal[a ^ 1] = b, b ^ 1
    out = []
    try:
        for c in used:
            if sorted(literal[l] for l in clauses[total-1-c]) != sorted(after[size-1-place[c]]):
                return None
        for clause, hints in steps:
            out.append(([literal[l] for l in clause], [size-1-place[total-1-h] if h < total else h-total+size for h in hints]))
    except KeyError:
        return None
    return small, premises, out, after
