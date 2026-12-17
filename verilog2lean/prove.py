"""Mine candidates from the actual synthesized module, then discharge with Lean.

No specification is inferred from a successful compile. The checker's result,
proof text, required properties, and any failed attempt are kept separately.
"""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

from .frontend import digest, elaborate
from .lower import Circuit, Unsupported


def constant(bits):
    if bits and all(b in ("0", "1") for b in bits):
        return int("".join(reversed(bits)), 2)
    return None


def discover(c):
    """Structural guesses, never granted as facts or used as assumptions."""
    props = []
    for name, p in c.module["ports"].items():
        if p["direction"] != "output":
            continue
        bits = p["bits"]
        k = 0
        while k < len(bits) and bits[k] in ("0", "1"):
            k += 1
        if k:
            props.append(dict(kind="low", port=name, bits=k, value=constant(bits[:k])))
    cells = c.module["cells"]
    for r in c.info["registers"]:
        dff = cells[r["cell"]]
        q = dff["connections"]["Q"]
        if "SRST" not in dff["connections"]:
            continue
        reset = dff["connections"]["SRST"]
        primary = next((p["name"] for p in c.info["inputs"] if
                        c.module["ports"][p["name"]]["bits"] == reset), None)
        if primary is None:
            continue
        for comp in cells.values():
            if comp["type"] != "$eq":
                continue
            a, b = (comp["connections"][key] for key in ("A", "B"))
            value = constant(b) if a == q else constant(a) if b == q else None
            if value is not None and 0 < value < (1 << len(q))-1:
                props.append(dict(kind="bound", register=r["name"], value=value,
                     reset=primary, active=int(dff["parameters"]["SRST_POLARITY"], 2)))
    return list({json.dumps(p, sort_keys=True):p for p in props}.values())


def lookup(c, bank, name):
    matches = [r for r in c.info[bank] if r["name"] == name]
    if len(matches) != 1:
        raise Unsupported(f"{name!r} does not identify one of {bank}")
    x = matches[0]
    return x["width"], x["id"]


def names(c, banks):
    return ", ".join(f"{k}{start}" for k in banks for start in range(0, len(c.bindings[k]), 32))


def unfold(c):
    decls = names(c, c.bindings)
    return ("-BitVec.toNat_add, -BitVec.toNat_ofBool, -BitVec.toNat_setWidth, Netlist.observe, "
            "Netlist.step, Program.tick, Program.wires, Netlist.source, design, bank_gates, "
            f"bank_next, bank_outputs, {decls}, install, write, Binding.source, Expr.eval, "
            "Binary.apply, Cmp.apply")


def proof(c, p, label):
    fields = {"low": {"kind","port","bits","value"},
              "bound": {"kind","register","value","reset","active"},
              "equation": {"kind","port","op","args"}}
    if (not isinstance(p,dict) or not isinstance(p.get("kind"),str)
            or set(p) != fields.get(p["kind"])):
        raise Unsupported("unknown property or unexpected contract fields")
    if p["kind"] == "low":
        width, idx = lookup(c, "outputs", p["port"])
        k, v = p["bits"], p["value"]
        if type(k) != int or type(v) != int or not 0 < k <= width or not 0 <= v < 2**k:
            raise Unsupported("invalid slice or value")
        return f"""theorem {label} (s i : Env) :
    (design.observe s i {width} {idx}).extractLsb' 0 {k} = {v} := by
  change (install (bank_outputs.map Binding.source) zeros
    (fun _ r => r.read (design.source.wires install s i)) {width} {idx}).extractLsb' 0 {k} = {v}
  generalize design.source.wires install s i = wires
  simp [bank_outputs, {names(c,['outputs'])}, Binding.source, install, write, Expr.eval,
    BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_of_add_le]
  all_goals try exact BitVec.extractLsb'_append_eq_right
theorem {label}_always (s : Env) (u : Nat → Env) (t : Nat) :
    (design.compiledObserve (design.compiledStateAt s u t) (u t) {width} {idx}).extractLsb' 0 {k} = {v} := by
  rw [compiled_trace]
  exact {label} _ _
#print axioms {label}_always"""
    if p["kind"] == "bound":
        width, idx = lookup(c, "registers", p["register"])
        rw, reset = lookup(c, "inputs", p["reset"])
        v, active = p["value"], p["active"]
        if rw != 1 or type(active) != int or active not in (0, 1) or type(v) != int or not 0 <= v < (1<<width)-1:
            raise Unsupported("invalid reset or vacuous bound")
        return f"""theorem {label}_step (s i : Env) (h : s {width} {idx} ≤ {v}) :
    design.step s i {width} {idx} ≤ {v} := by
  by_cases eq : (s {width} {idx}).toNat = {v}
  all_goals simp [← BitVec.toNat_inj, eq, {unfold(c)}]
  all_goals repeat' split
  all_goals simp_all [BitVec.ofBool, BitVec.le_def] <;> omega
theorem {label}_reset (s i : Env) (h : i 1 {reset} = {active}) :
    design.step s i {width} {idx} ≤ {v} := by
  simp [h, {unfold(c)}, BitVec.le_def]
theorem {label}_always (s : Env) (u : Nat → Env) (h : u 0 1 {reset} = {active}) (t : Nat) :
    design.compiledStateAt s u (t+1) {width} {idx} ≤ {v} := by
  rw [Netlist.stateAt_correct]
  induction t with
  | zero => exact {label}_reset s (u 0) h
  | succ n ih => exact {label}_step _ _ ih
#print axioms {label}_always"""
    if p["kind"] == "equation":
        if not isinstance(p["args"],list) or not isinstance(p["op"],str):
            raise Unsupported("invalid equation arguments")
        w, idx = lookup(c,"outputs",p["port"])
        terms = [lookup(c, "inputs", x) for x in p["args"]]
        if not all(m == w for m,_ in terms):
            raise Unsupported("equation widths must agree")
        ops = dict(add="+", sub="-", mul="*", xor="^^^", bitAnd="&&&", bitOr="|||")
        if p["op"] in ops and len(terms) == 2:
            rhs = f"i {w} {terms[0][1]} {ops[p['op']]} i {w} {terms[1][1]}"
        elif p["op"] == "gray" and len(terms) == 1:
            j = terms[0][1]
            rhs = f"i {w} {j} ^^^ (i {w} {j} >>> 1)"
        else:
            raise Unsupported("unknown operator or arity")
        if p["op"] == "gray" and w <= 10:
            finish = f"  all_goals generalize i {w} {j} = x; revert x; decide +kernel"
        else:
            finish = """  all_goals
    ext n hn
    simp [BitVec.getElem_append, BitVec.getElem_extractLsb', BitVec.getElem_ushiftRight]
    all_goals split <;> simp_all <;> omega"""
        return f"""theorem {label} (s i : Env) :
    design.compiledObserve s i {w} {idx} = {rhs} := by
  rw [Netlist.observe_correct]
  simp [-BitVec.extractLsb'_toNat, -BitVec.toNat_xor, {unfold(c)}]
{finish}
#print axioms {label}"""
    raise Unsupported("unknown property type")


def check(model, props, dest, timeout=180):
    if dest.resolve() == model.resolve() or dest.suffix != ".lean":
        raise Unsupported("choose a separate .lean proof path")
    dest.parent.mkdir(parents=True, exist_ok=True)
    report = dest.with_suffix(".json")
    report.write_text(json.dumps(dict(status="unresolved", tokens=None))+"\n")
    meta = json.loads(model.with_suffix(".json").read_bytes())
    base = model.read_text()
    if digest(base.encode()) != meta["lean_sha256"]:
        raise Unsupported("model digest mismatch")
    m, fresh = elaborate([s["path"] for s in meta["sources"]], meta["top"],
                         meta["parameters"], meta["defines"], sv2v=bool(meta.get("sv2v")),
                         defer=meta.get("defer", False), yosys_memory_mib=meta.get("yosys_memory_mib"))
    c = Circuit(m, True, events=meta.get("event_mode",False), ports_only=meta.get("ports_only",False)).build()
    if (fresh.get("sv2v") != meta.get("sv2v") or fresh["sources"] != meta["sources"] or c.emit() != base or
        fresh["netlist_sha256"] != meta["netlist_sha256"]):
        raise Unsupported("re-elaboration drift")
    if props is None:
        props = discover(c)
    if not isinstance(props,list) or not props:
        raise Unsupported("no property obligations")
    obligations = [proof(c, p, f"property_{n}") for n,p in enumerate(props, 1)]
    code = base+"\nnamespace Generated\nset_option linter.unusedSimpArgs false\n"+"\n".join(obligations)+"\nend Generated\n"
    dest.write_text(code)
    start = time.monotonic()
    env = dict(os.environ, LEAN_PATH=str(Path(".lake/build/lib/lean").absolute()))
    log = dest.with_suffix(".log")
    proc = subprocess.run(["lean","-DwarningAsError=true",str(dest)], env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    log.write_text(proc.stdout)
    audits = re.findall(r"^'Generated\.(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
                        proc.stdout, re.MULTILINE)
    expected = ["compiled_trace"] + [f"property_{n}"+("" if p["kind"]=="equation" else "_always")
                                    for n,p in enumerate(props,1)]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    extra = sorted({x.strip() for _,d in audits for x in d.split(",") if x.strip()} - allowed)
    ok = proc.returncode == 0 and not extra and sorted(n for n,_ in audits)==sorted(expected)
    result = dict(status="checked" if ok else "unresolved", properties=props, seconds=time.monotonic()-start,
                  declarations=[n for n,_ in audits], expected=expected,
                  peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                  unexpected_axioms=extra, proof_sha256=digest(code.encode()), model_sha256=meta["lean_sha256"],
                  netlist_sha256=meta["netlist_sha256"], tokens=None)
    report.write_text(json.dumps(result, indent=2)+"\n")
    if not ok:
        raise Unsupported(f"unresolved obligations, see {log}")
    return result


def contract_object(pairs):
    if len(dict(pairs)) != len(pairs):
        raise Unsupported("duplicate contract key")
    return dict(pairs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--contract", type=Path)
    args = parser.parse_args()
    try:
        props = None
        if args.contract:
            if (args.out.suffix != ".lean" or args.out.resolve() == args.model.resolve() or
                    args.contract.resolve() in {args.out.with_suffix(ext).resolve()
                                                for ext in (".lean", ".log", ".json")}):
                raise Unsupported("choose independent model, contract and proof paths")
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.with_suffix(".json").write_text('{"status":"unresolved","tokens":null}\n')
            props = json.loads(args.contract.read_text(), object_pairs_hook=contract_object)
            if not isinstance(props,list) or not props:
                raise Unsupported("expected a nonempty list of properties")
        print(json.dumps(check(args.model, props, args.out), indent=2))
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        parser.exit(1, f"Proof generation failed: {e}\n")


if __name__ == "__main__":
    main()
