"""Prove a system of stream blocks from the contracts of its blocks.

  python3 -m verilog2lean.compose blocks.sv top.sv --top pipeline --folder build/system

The top module may contain only instances of blocks with valid and ready wires, connected
port to port, with a common clock and reset: a chain, or two chains that meet in a merge.
The tool

1. proves the contract of each module by itself (contract.py), one file for each,
2. translates the top module, which gives one flat circuit without instances,
3. proves that each run of the flat circuit is a run of the composition of the separate
   blocks, with the same wires at the ports (Verilog2Lean/Attach.lean),
4. derives the contract of the flat circuit from the contracts alone (Compose.lean).

A block can be replaced by any other one that meets a contract. Then only its own proof
and the comparison in step 3 change."""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from .contract import HEAD, Sources, audited, block_text, compile_lean, fact_text, interface, namespaced, proof_text, prove, said, widths
from .expr import Unsupported
from .frontend import executable, ident
from .induct import WORK, Prover, certify, listed, term
from .mine import eq, shifted, wire
from .refute import Limit


@dataclass
class Instance:
    path: str
    module: str
    params: dict
    pins: dict          # Net of the top module at each port.
    proved: object = None
    name: str = ""      # Of its Lean file.


def hierarchy(sources, top, params):
    """The instances in the top module and the nets at its own ports."""
    flags = " ".join("-D"+ident(d) for d in sources.defines)
    chosen = " ".join(f"-set {ident(k)} {int(v)}" for k, v in sorted(params.items()))
    with TemporaryDirectory(dir=".") as td:
        out, tool = Path(td)/"tree.json", executable(False)
        tool = str(Path(tool).resolve()) if os.path.dirname(tool) else tool
        script = (f"read_verilog -sv -noautowire {flags} {' '.join(sources.files)}; " + (f"chparam {chosen} {ident(top)}; " if chosen else "") +
                  f"hierarchy -check -top {ident(top)}; proc; opt_clean; write_json {out}")
        p = subprocess.run([tool, "-q", "-p", script], capture_output=True, text=True, timeout=120)
        if p.returncode:
            raise Unsupported("Yosys failed: " + p.stderr[-800:])
        design = json.loads(out.read_text())["modules"]
    found, whole = [], design[top]
    for name, c in whole["cells"].items():
        body = design.get(c["type"])
        if body is None:
            raise Unsupported(f"{top} contains logic of its own ({name}), not only blocks")
        numbers = {k: int(v, 2) for k, v in body.get("parameter_default_values", {}).items()}
        found.append(Instance(name, body["attributes"].get("hdlname", c["type"]).lstrip("\\"), numbers, c["connections"]))
    return found, {k: p["bits"] for k, p in whole["ports"].items()}


def camel(name):
    return "".join(x[:1].upper()+x[1:] for x in re.split(r"[^A-Za-z0-9]+", name))


# The flat circuit with copies of the blocks

class Joint(Prover):
    """The flat circuit with additional gates. Only for proofs, never simulated."""
    def __init__(self, circuit):
        self.gates = {i: e.tree for i, e in circuit.bindings["gates"]}
        self.next = {i: e.tree for i, e in circuit.bindings["next"]}
        self.outputs, self.order, self.known, self.calls, self.assumed = {}, {i: k for k, i in enumerate(self.next)}, {}, 0, []


def plugged(t, table, offset):
    """A term of a block over the wires of the joint circuit."""
    if t[0] == "input":
        return table.get(t[2]) or wire(t[1], t[2]+offset)
    return tuple(plugged(x, table, offset) if type(x) is tuple else x for x in t)


def seat(flat, block, path, label):
    """What stands in the flat circuit for each port, register and output of an instance."""
    names, table = flat.module["netnames"], {}
    def there(bits, where):
        """Terms for bits of the block, found by the names of its nets."""
        out = []
        for b in bits:
            if b in ("0", "1"):
                out.append(b)
            elif b not in where:
                raise Unsupported(f"{label}: a register of the block has no name")
            else:
                name, k = where[b]
                row = names.get(f"{path}.{name}")
                if row is None:
                    raise Unsupported(f"{label}: the flat circuit has no net {path}.{name}")
                out.append(row["bits"][k])
        return flat.read(out).tree
    where = {}
    for name, w in block.module["netnames"].items():
        if not w["hide_name"]:
            for k, b in enumerate(w["bits"]):
                if type(b) is int:
                    where.setdefault(b, (name, k))
    for bank in ("inputs", "outputs"):
        for r in block.info[bank]:
            table[r["id"]] = flat.read(names[f"{path}.{r['name']}"]["bits"]).tree
    for r in block.info["registers"]:
        if r["kind"] == "$mem_v2":
            same = [x for x in flat.info["registers"] if x["kind"] == "$mem_v2" and x["name"].replace("\\", "") == f"{path}.{r['name']}" and x["width"] == r["width"]]
            if len(same) != 1:
                raise Unsupported(f"{label}: the flat circuit has no memory {path}.{r['name']}")
            table[r["id"]] = wire(r["width"], same[0]["id"])
        else:
            table[r["id"]] = there(block.module["cells"][r["cell"]]["connections"]["Q"], where)
    return table


# Connections

@dataclass
class Link:
    """A stream between a sender and a receiver, each an instance or None for the top module."""
    number: int
    sender: object
    receiver: object
    width: int


def connect(top_face, info, ports, instances):
    """All streams of the top module, by the nets that carry them."""
    label = {r["id"]: r["name"] for bank in ("inputs", "outputs") for r in info[bank]}
    ends = {}
    def add(side, owner, pins, names, s, reset=None):
        key = (tuple(pins[names[s.valid]]), tuple(pins[names[s.data]]), tuple(pins[names[s.ready]]))
        if key in ends.setdefault(side, {}):
            raise Unsupported(f"stream {s.name} of {owner.path if owner else 'the top module'} has two ends")
        ends[side][key] = (owner, s)
    for s in top_face.inputs:
        add("from", None, ports, label, s)
    add("to", None, ports, label, top_face.output)
    for x in instances:
        names = {r["id"]: r["name"] for bank in ("inputs", "outputs") for r in x.proved.circuit.info[bank]}
        if tuple(x.pins[names[x.proved.face.reset]]) != tuple(ports[label[top_face.reset]]) or x.proved.face.high != top_face.high:
            raise Unsupported(f"{x.path} has another reset than the top module")
        for s in x.proved.face.inputs:
            add("to", x, x.pins, names, s)
        add("from", x, x.pins, names, x.proved.face.output)
    if set(ends["from"]) != set(ends["to"]):
        raise Unsupported("some stream is not connected port to port: valid, ready and data have to come from the same two ports")
    return [Link(n, ends["from"][key], ends["to"][key], ends["from"][key][1].width) for n, key in enumerate(ends["from"])]


def chain(links, end):
    """The blocks behind the stream `end`, from its far end, as (first links, blocks, merge or None)."""
    blocks = []
    while True:
        owner, _ = end.sender
        if owner is None or len(owner.proved.face.inputs) == 2:
            return end, blocks[::-1], owner
        if any(x is owner for x, _ in blocks):
            raise Unsupported("the blocks form a loop")
        before = next(l for l in links if l.receiver[0] is owner)
        blocks.append((owner, (before, end)))
        end = before


# Lean

class System:
    """Terms for a chain of blocks, or for two chains that meet: component, contract and run."""
    def __init__(self, links):
        end = next(l for l in links if l.receiver[0] is None)
        first, after, merge = chain(links, end)
        self.order = []     # Instances in the order of the component.
        if merge is None:
            self.sources, self.merge = [first], None
            self.term, self.contract, self.run, caps, self.fns = *self.series(after)[:3], *self.series(after)[3:]
            self.caps = [caps]
            self.order = [x for x, _ in after]
        else:
            sides, parts = [], []
            for s in merge.proved.face.inputs:
                link = next(l for l in links if l.receiver[0] is merge and l.receiver[1] is s)
                source, blocks, other = chain(links, link)
                if other is not None:
                    raise Unsupported("more than one merge")
                sides.append(source)
                parts.append(self.series(blocks, source))
                self.order += [x for x, _ in blocks]
            self.sources, self.merge = sides, merge
            a, b, m = *parts, merge
            self.order += [m, *(x for x, _ in after)]
            both = lambda f, g: f"((Comp.par_from _ _ _ _ _ _ _ _ _).mpr ⟨{f}, {g}⟩)"
            joined = f"((Comp.seq_from _ _ _ _ _ _ _).mpr ⟨_, {both(a[2], b[2])}, {self.runs(m)}⟩)"
            self.term, self.contract, self.run = f"(({a[0]} ∥ {b[0]}) ⋙ {m.name}.block.comp)", f"(par_join {a[1]} {b[1]} {m.name}.contract)", joined
            cap = len(m.proved.view.cells)
            self.caps = [a[3]+cap, b[3]+cap]
            own = [[] if f[0] == "input" else [f"{m.name}.f{k}"] for f, k in zip(m.proved.fns, "₁₂")]
            self.fns = [a[4]+own[0], b[4]+own[1]]
            if after:
                p = self.series(after)
                self.term, self.contract = f"({self.term} ⋙ {p[0]})", f"(join_seq {self.contract} {p[1]})"
                self.run = f"((Comp.seq_from _ _ _ _ _ _ _).mpr ⟨_, {self.run}, {p[2]}⟩)"
                self.caps, self.fns = [x+p[3] for x in self.caps], [x+p[4] for x in self.fns]
            self.first = None
            return
        self.fns = [self.fns]

    @staticmethod
    def runs(x):
        return f"(run_{camel(x.path)} s u)"

    def series(self, blocks, source=None):
        """(component, contract, run, capacity, functions) of blocks in a row, or of a plain wire."""
        if not blocks:
            return f"(Comp.wire Bool (Stream (BitVec {source.width})))", "wire_meets", "(wire_from _ _)", 0, []
        parts = [(f"{x.name}.block.comp", f"{x.name}.contract", self.runs(x), len(x.proved.view.cells),
                  [] if x.proved.fns[0][0] == "input" else [f"{x.name}.f"]) for x, _ in blocks]
        term, proof, run, cap, fns = parts[-1]
        for t, c, r, n, f in reversed(parts[:-1]):
            term, proof, cap, fns = f"({t} ⋙ {term})", f"(stage_seq {c} {proof})", n+cap, f+fns
            run = f"((Comp.seq_from _ _ _ _ _ _ _).mpr ⟨_, {r}, {run}⟩)"
        return term, proof, run, cap, fns


def functions(names):
    """The composition of the functions, the first one applied first."""
    return "id" if not names else names[0] if len(names) == 1 else "(" + " ∘ ".join(reversed(names)) + ")"


def document(name, flat, face, instances, links, seconds=120):
    """Lean text for the flat circuit and its contract, and the system that it refines."""
    lo = min([i for i, _ in flat.bindings["gates"]] + [i for i, _ in flat.bindings["outputs"]])
    top = min(i for i, _ in flat.bindings["outputs"])
    system, joint, serial, seats = System(links), Joint(flat), flat.serial, []
    outputs = {i: e.tree for i, e in flat.bindings["outputs"]}
    # The streams of the flat circuit in the order of the component.
    ordered = [l.sender[1] for l in system.sources]
    face = type(face)(face.reset, face.high, ordered, face.output)
    for x in instances:
        block, offset = x.proved.circuit, serial
        table = seat(flat, block, x.path, x.path)
        gates = [(i+offset, e.w, plugged(e.tree, table, offset)) for i, e in block.bindings["gates"]]
        joint.gates.update((i, t) for i, _, t in gates)
        serial += block.serial
        seats.append((x, table, offset, gates))
    out = ["".join(f"import {n}\n" for n in dict.fromkeys(x.name for x in instances)) + namespaced(flat, name), "section", *HEAD]
    # Blocks, nets and copies.
    streams = [*ordered, face.output]
    out += [*block_text(face), f"theorem shape : shaped design {lo} {top} = true := by decide +kernel", f"theorem proper : block.proper {lo} = true := by decide +kernel"]
    def net(l):
        owner, s = l.sender
        if owner is None:
            return wire(1, s.valid), wire(s.width, s.data), outputs[s.ready]
        table = next(t for x, t, _, _ in seats if x is owner)
        return table[s.valid], table[s.data], table[s.ready]
    for l in links:
        ends = [f"{s[0].path}.{s[1].name}" if s[0] else s[1].name for s in (l.sender, l.receiver)]
        v, d, r = net(l)
        out += [f"/-- From {ends[0]} to {ends[1]}. -/", f"def net{l.number} : Net {l.width} := ⟨{term(v)}, {term(d)}, {term(r)}⟩"]
    for x, table, offset, gates in seats:
        c = camel(x.path)
        width = {i: t[1] for i, t in table.items()}
        rows = [f"⟨{width[i]}, {i}, {term(t)}⟩" for i, t in sorted(table.items())]
        out += [f"/-- The place of {x.path} in the flat circuit. -/", f"def seat_{c} : Seat := ⟨{listed(rows)}, {offset}⟩",
                f"def copy_{c} : List Binding := {listed([f'⟨{w}, {i}, {term(t)}⟩' for i, w, t in gates])}",
                f"theorem copy_{c}_same : seat_{c}.gates {x.name}.design = copy_{c} := by with_unfolding_all rfl"]
    copies = [f"copy_{camel(x.path)}" for x in instances]
    whole = copies[-1]
    for c in reversed(copies[:-1]):
        whole = f"({c} ++ {whole})"
    out += [f"def copies : List Binding := {whole}", "/-- The flat circuit with a copy of the logic of each block. -/", "abbrev both : Netlist := joint design copies",
            f"theorem both_shape : shaped both {min(lo, *joint.gates)} {serial+1} = true := by decide +kernel",
            f"theorem copies_high : copies.all (fun b => decide ({top} ≤ b.id)) = true := by decide +kernel"]
    # Each instance runs as its module.
    for k, (x, table, offset, gates) in enumerate(seats):
        c, block = camel(x.path), x.proved.circuit
        f = lambda t: plugged(t, table, offset)
        facts = [("over", eq(shifted(f(wire(e.w, i)), 2, 1), shifted(f(e.tree), 2, 0))) for i, e in block.bindings["next"]]
        facts += [("at", 0, eq(f(wire(e.w, i)), f(e.tree))) for i, e in block.bindings["outputs"]]
        groups, todo = [], [facts]
        while todo:
            group = todo.pop(0)
            try:
                proof = certify(joint, 2, [], group, seconds)
            except Unsupported:
                raise Unsupported(f"{x.path} does not behave as {x.module} alone in every state of the flat circuit") from None
            if proof[3] > WORK and len(group) > 1:
                todo[:0] = [group[:len(group)//2], group[len(group)//2:]]
            else:
                groups.append((group, proof))
        given = []
        for n, (group, proof) in enumerate(groups):
            out += [f"def facts_{c}_{n} : List Fact := {listed(map(fact_text, group))}", f"def proof_{c}_{n} : Proof := {proof_text(proof)}",
                    f"theorem given_{c}_{n} : check both proof_{c}_{n} [] facts_{c}_{n} = true := by decide +kernel"]
            given.append((f"facts_{c}_{n}", f"check_sound both_shape given_{c}_{n} s u t (fun _ h => by cases h)"))
        everything, proof = given[-1]
        for n, p in reversed(given[:-1]):
            everything, proof = f"({n} ++ {everything})", f"(List.forall_mem_append.mpr ⟨{p}, {proof}⟩)"
        inside = "List.mem_append_right _ (" + "List.mem_append_right _ ("*k + ("List.mem_append_left _ m" if k+1 < len(seats) else "m") + ")"*(k+1)
        pins = x.proved.face
        mine = [l for l in links if l.receiver[0] is x or l.sender[0] is x]
        nets = [next(l for l in mine if l.receiver[0] is x and l.receiver[1] is s).number for s in pins.inputs] + [next(l for l in mine if l.sender[0] is x).number]
        wires = [f"(net{n}.chan (trace both s u))" for n in nets]
        into = wires[0] if len(nets) == 2 else f"({wires[0]}.pair {wires[1]})"
        meets = [f"seat_{c}.meets {x.name}.{p} net{n}" for p, n in zip("xyz", nets)]
        sh = f"{x.name}.behaviour_shape"
        out += [f"theorem facts_{c}_same : seat_{c}.facts {x.name}.design = {everything} := by with_unfolding_all rfl",
                f"theorem free_{c} : seat_{c}.free {x.name}.design = true := by decide +kernel",
                f"theorem inside_{c} : ∀ g ∈ seat_{c}.gates {x.name}.design, g ∈ both.gates :=",
                f"  fun _ m => by rw [copy_{c}_same] at m; exact {inside}",
                f"theorem holds_{c} (s : Env) (u : Nat → Env) (t : Nat) : ∀ f ∈ seat_{c}.facts {x.name}.design, f.Holds 2 (from_ both s u t) := by",
                f"  rw [facts_{c}_same]; exact {proof}",
                *(f"theorem at_{c}_{p} : {m} := ⟨rfl, rfl, rfl⟩" for p, m in zip("xyz", meets)),
                f"theorem at_{c}_reset : seat_{c}.wiring 1 {pins.reset} = .input {face.reset} := rfl",
                f"/-- What {x.path} does in the flat circuit is what {x.module} does alone. -/",
                f"theorem run_{c} (s : Env) (u : Nat → Env) : {x.name}.block.comp.From (Verilog2Lean.Circuit.connect seat_{c}.wiring (trace both s u 0))",
                f"    (level (.input {face.reset}) {str(face.high).lower()} (trace both s u)) {into} {wires[-1]} := by",
                f"  have h := seat_{c}.runs {sh} both_shape free_{c} inside_{c} holds_{c} s u",
                f"  exact Seat.{'stage' if len(nets) == 2 else 'join'} (n := {x.name}.design) (reset := {pins.reset}) (high := {str(pins.high).lower()}) "
                + " ".join(f"({p} := {x.name}.{p}) ({q} := net{n})" for p, q, n in zip("xyz", "abc", nets)) + f" (V := trace both s u) {sh} {x.name}.proper h at_{c}_reset "
                + " ".join(f"at_{c}_{p}" for p, _ in zip("xyz", nets))]
    # The system.
    names = ["x", "y", "z"][:len(streams)]
    low = "(by decide)"
    shows = []
    for n, s in zip(names[:-1], ordered):
        number = next(l.number for l in system.sources if l.sender[1] is s)
        out.append(f"theorem shows_{n} : Shows design copies {n} net{number} := shows_in shape copies_high {low} {low} (List.mem_of_getElem? (i := {row(flat, s.ready)}) rfl) (by decide)")
        shows.append(f"shows_{n}")
    z, end = face.output, next(l.number for l in links if l.receiver[0] is None)
    out.append(f"theorem shows_{names[-1]} : Shows design copies {names[-1]} net{end} := shows_out shape copies_high {low} "
               f"(List.mem_of_getElem? (i := {row(flat, z.valid)}) rfl) (List.mem_of_getElem? (i := {row(flat, z.data)}) rfl) (by decide) (by decide)")
    shows.append(f"shows_{names[-1]}")
    kind = "stage" if len(ordered) == 1 else "join"
    fold = ", ".join(f"{x}.chan" for x in shows)
    contract = f"{kind} {' '.join(map(str, system.caps))} {' '.join(map(functions, system.fns))}"
    left = " ⊗ ".join(f"Stream (BitVec {s.width})" for s in ordered)
    out += ["/-- The separate blocks, connected. -/", f"def system : Comp Bool ({left}) (Stream (BitVec {z.width})) :=\n  {system.term}",
            "/-- Whatever the flat circuit can show at its ports, the connected blocks can show. -/",
            "theorem refines : block.comp.Refines system :=",
            f"  refines_{kind} shape proper fun s u => ⟨_, by",
            f"    rw [level_eq shape copies_high (by decide), {fold}]",
            f"    exact {system.run}⟩",
            "/-- The contract of the connected blocks follows from their contracts. -/",
            f"theorem system_contract : system.Meets ({contract}) := {system.contract}",
            "/-- The contract of the flat circuit, for every infinite run in any surroundings. -/",
            f"theorem contract : block.comp.Meets ({contract}) := refines.meets system_contract"]
    chans = " ".join(f"(chan design s u {n} {s.width})" for n, s in zip(names, streams))
    out += ["/-- The same about the samples of the flat circuit, from any first state. -/",
            f"theorem every_run (s : Env) (u : Nat → Env) : {kind.capitalize()} {contract[len(kind)+1:]} (resets {face.reset} {str(face.high).lower()} (trace design s u)) {chans} :=",
            "  (Block.meets_iff shape proper).mp contract s u"]
    ins = [(1, s.valid) for s in ordered] + [(s.width, s.data) for s in ordered] + [(1, z.ready), (1, face.reset)]
    outs = [(1, s.ready) for s in ordered] + [(1, z.valid), (z.width, z.data)]
    parts = [f"trace design s u t {w} {i} = u t {w} {i}" for w, i in ins] + [
        f"trace design s u t {w} {i} = design.compiledObserve (design.compiledStateAt s u t) (u t) {w} {i}" for w, i in outs]
    proofs = ["trace_input shape (by decide) (by decide +kernel) s u t"]*len(ins) + ["trace_output shape (by decide +kernel) s u t"]*len(outs)
    out += ["/-- The samples at the ports are the inputs and the observed outputs of the compiled model. -/",
            "theorem pins (s : Env) (u : Nat → Env) (t : Nat) :\n    " + " ∧\n    ".join(parts) + " :=", "  ⟨" + ",\n   ".join(proofs) + "⟩",
            "end", f"end {name}", *(f"#print axioms {name}.{t}" for t in THEOREMS)]
    return "\n".join(out) + "\n", system


THEOREMS = ("refines", "system_contract", "contract", "every_run", "pins")


def row(circuit, number):
    """Place of an output in the list of the model."""
    return next(k for k, (i, _) in enumerate(circuit.bindings["outputs"]) if i == number)


def build(sources, top, params, folder, name=None, reset=None, seconds=120, tell=lambda text: None):
    """Prove all blocks and the system. Files of blocks that are there already and fit are used again."""
    folder.mkdir(parents=True, exist_ok=True)
    instances, ports = hierarchy(sources, top, params)
    proved = {}
    for x in instances:
        defaults = sources.modules.get(x.module, {})
        extra = "".join(f"_{k}{v}" for k, v in x.params.items() if defaults.get(k) != str(v))
        x.name = camel(x.module) + extra
        if x.name not in proved:
            path, params_ = folder/f"{x.name}.lean", x.params
            before = path.read_text() if path.exists() and path.with_suffix(".olean").exists() else None
            found, search, meta = prove(sources, x.module, params_, path, seconds=seconds)
            if found is None:
                from .breach import report
                raise Unsupported(report(search, meta, path))
            if path.read_text() != before:
                compile_lean(path, [f"{x.name}.contract"])
            proved[x.name] = found
            tell(f"{x.name}: {said(found)}")
        x.proved = proved[x.name]
    flat, meta = sources.circuit(top, params)
    face = interface(flat.info, reset)
    links = connect(face, flat.info, ports, instances)
    name = name or camel(top)
    path = folder/f"{name}.lean"
    text, system = document(name, flat, face, instances, links)
    path.write_text(text)
    took = compile_lean(path, [f"{name}.{t}" for t in THEOREMS])
    path.with_suffix(".json").write_text(json.dumps(dict(meta, status="proved", capacity=system.caps, blocks={x.path: x.name for x in instances},
                                                         lean_seconds=round(took, 1)), indent=2)+"\n")
    into = " and ".join(s.sender[1].name for s in system.sources)
    tell(f"{name}: contract holds for the flat circuit: {into} -> {face.output.name}, at most {' and '.join(map(str, system.caps))} words inside")
    return system


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("files", nargs="+")
    p.add_argument("--top", required=True)
    p.add_argument("--folder", type=Path, required=True, help="place for the Lean files, one for each block and one for the system")
    p.add_argument("--name", help="name of the system's file and namespace (default: from the top module)")
    p.add_argument("-P", "--param", action="append", default=[])
    p.add_argument("-D", "--define", action="append", default=[])
    p.add_argument("--reset", help="name of the reset input of the top module")
    p.add_argument("--function", action="append", default=[], metavar="BLOCK=MODULE", help="module with the function of a block")
    p.add_argument("--view", action="append", default=[], metavar="BLOCK=MODULE", help="module that reads the words inside a block")
    p.add_argument("--seconds", type=float, default=120, help="search time for each block")
    args = p.parse_args()
    try:
        pairs = lambda rows: dict(x.split("=", 1) for x in rows)
        sources = Sources(args.files, args.define, functions=pairs(args.function), views=pairs(args.view))
        build(sources, args.top, {k: int(v, 0) for k, v in pairs(args.param).items()}, args.folder, args.name, args.reset, args.seconds, lambda x: print(x, flush=True))
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as e:
        p.exit(1, f"No contract: {e}\n")


if __name__ == "__main__":
    main()
