"""Certify the register bank against independently structured cell records."""
import argparse
import json
from pathlib import Path
import os
import subprocess
from .frontend import digest, elaborate
from .lower import Circuit, param, Unsupported
from .expr import lit


def cells(c):
    result = []
    for r in c.info["registers"]:
        cell = c.module["cells"][r["cell"]]
        wires = cell["connections"]
        def control(key):
            if key not in wires:
                return "⟨.lit 0, true⟩"
            positive = param(cell,key+"_POLARITY")
            if positive not in (0,1):
                raise Unsupported("bad polarity")
            return f"⟨{c.read(wires[key])}, {str(bool(positive)).lower()}⟩"
        key = "ARST" if "ARST" in wires else "SRST"
        w,idx = r["width"],r["id"]
        d = c.read(wires["D"])
        val = lit(w,0)
        if key in wires:
            val = c.read(list(reversed(cell["parameters"][key+"_VALUE"])))
        event = "none" if "event" not in r else "some "+str(r["event"])
        result.append(f"⟨{w}, {idx}, .{cell['type'][1:]}, {d}, {control('EN')}, {control(key)}, {val}, {event}⟩")
    if not result:
        raise Unsupported("empty register bank")
    return result


def certificate(c):
    # Independent decoding reuses only pin-to-expression wiring. Never guess
    # whether X choices created by separate traversals denote the same signal.
    c.nondet = False
    records = cells(c)
    code = ["namespace Generated", "set_option maxRecDepth 16384",
            "set_option maxHeartbeats 12000000"]
    groups=[]
    for i in range(0,len(records),32):
        name = f"regs{i}"
        groups.append(name)
        code.append(f"def {name} : List Register := [\n  "+",\n  ".join(records[i:i+32])+"]")
    code.append("def hwRegisters : List Register := ["+", ".join(groups)+"].flatten")
    code.append("""theorem bank_matches : design.next = hwRegisters.map Register.binding := by rfl

theorem register_step (s i : Env) :
    design.compiledStep s i =
      install (hwRegisters.map Register.port) zeros
        (fun _ p => p.read (design.source.wires install s i)) :=
  design.registers_correct hwRegisters bank_matches s i

#print axioms bank_matches
#print axioms register_step
end Generated""")
    return "\n".join(code)+"\n"


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model",type=Path)
    parser.add_argument("--out",type=Path,required=True)
    args=parser.parse_args()
    if args.out.resolve()==args.model.resolve() or args.out.suffix!=".lean":
        parser.error("use a separate .lean target")
    meta=json.loads(args.model.with_suffix(".json").read_bytes())
    m,prov=elaborate([s["path"] for s in meta["sources"]],meta["top"],meta["parameters"],meta["defines"],
                     sv2v=bool(meta.get("sv2v")),defer=meta.get("defer",False),
                     yosys_memory_mib=meta.get("yosys_memory_mib"))
    c=Circuit(m,True,events=meta.get("event_mode",False),ports_only=meta.get("ports_only",False)).build()
    model = c.emit()
    if (model!=args.model.read_text() or digest(model.encode())!=meta["lean_sha256"] or
        any(meta.get(k)!=prov.get(k) for k in ("netlist_sha256","sources","sv2v"))):
        parser.error("model or elaboration drift")
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text("import Verilog2Lean.Register\n"+model+"\n"+certificate(c))
    env = dict(os.environ, LEAN_PATH=str(Path(".lake/build/lib/lean").absolute()))
    subprocess.run(["lean","-DwarningAsError=true",str(args.out)],env=env,check=True)
    print("Checked",len(c.info["registers"]),"register bindings")


if __name__ == "__main__":
    main()
