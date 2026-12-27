"""Check known-input trace certificates for 13 public PicoRV32 configurations."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REVISION = "ef203c2b0a3fb793280f5114941416c425c5b461"
SHA256 = "0836050971b3c6cdd28ac3b1e5719a67fb645161912bef1e472e63995ceb0622"
IMC = ["-P", "COMPRESSED_ISA=1", "-P", "ENABLE_MUL=1", "-P", "ENABLE_DIV=1"]
CORES = {
    "default": [],
    "imc": IMC,
    "irq": IMC + ["-P", "ENABLE_IRQ=1"],
    "rvfi": IMC + ["-D", "RISCV_FORMAL"],
    "fast": ["-P", "COMPRESSED_ISA=1", "-P", "ENABLE_DIV=1",
             "-P", "ENABLE_FAST_MUL=1", "-P", "BARREL_SHIFTER=1"],
    "slow": IMC + ["-P", "TWO_CYCLE_ALU=1", "-P", "TWO_CYCLE_COMPARE=1",
                   "-P", "ENABLE_REGS_DUALPORT=0"],
}
MODULES = ("regs", "pcpi_mul", "pcpi_fast_mul", "pcpi_div", "axi_adapter", "axi", "wb")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(directory, rtl, name, top, options):
    print(f"Checking {name}", flush=True)
    case = directory / name
    case.mkdir()
    model = case / "Model.lean"
    proof = case / "Certificate.lean"
    # The theorem is about the synthesized netlist. Use Yosys edge ordering
    # explicitly, without claiming agreement with every RTL simulator schedule.
    # Only the two register binding checks need a word-by-word expansion.
    # Keep non-power-of-two memories intact so out-of-range reads remain
    # explicit choices instead of producing undriven mux inputs in Yosys.
    bindings = name in ("imc", "rvfi")
    memory = ["--expand-memory"] if bindings else []
    subprocess.run([sys.executable, "-m", "verilog2lean", rtl, "--top", top,
                    *options, *memory, "--edge-order", "--nondet",
                    "--out", model], check=True)
    subprocess.run([sys.executable, "-m", "verilog2lean.known", model,
                    "--out", proof], check=True)
    info = json.loads(model.with_suffix(".json").read_text())
    report = json.loads(proof.with_suffix(".json").read_text())
    if (report["status"] != "checked" or report["unexpected_axioms"] != []
            or report["model_sha256"] != digest(model)
            or report["proof_sha256"] != digest(proof)
            or report["netlist_sha256"] != info["netlist_sha256"]):
        raise ValueError(f"Invalid certificate for {name}")
    if bindings:
        subprocess.run([sys.executable, "-m", "verilog2lean.registers", model,
                        "--out", case / "Registers.lean"], check=True)


def main():
    os.chdir(ROOT)
    os.environ["LEAN_NUM_THREADS"] = "1"
    Path("build").mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="pico-certificates-", dir="build"))
    print(f"Artifacts in {work}", flush=True)
    rtl = work / "picorv32.v"
    with tempfile.TemporaryDirectory() as repo:
        git = ["git", "-C", repo]
        subprocess.run([*git, "init", "--bare", "--quiet"], check=True)
        subprocess.run([*git, "fetch", "--quiet", "--no-tags", "--depth=1",
                        "https://github.com/YosysHQ/picorv32.git", REVISION],
                       check=True, timeout=180)
        data = subprocess.check_output([*git, "cat-file", "blob", REVISION + ":picorv32.v"])
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("PicoRV32 source digest mismatch")
    rtl.write_bytes(data)
    subprocess.run(["lake", "build"], check=True)
    cases = [(name, "picorv32", opts) for name, opts in CORES.items()]
    cases.extend((name, "picorv32_" + name, []) for name in MODULES)
    failures = []
    for name, top, options in cases:
        try:
            check(work, rtl, name, top, options)
        except (ValueError, subprocess.CalledProcessError) as exc:
            failures.append(name)
            print(f"{name} failed: {exc}", file=sys.stderr, flush=True)
    if failures:
        raise SystemExit("Failed configurations: " + ", ".join(failures))
    print(f"Checked {len(cases)} configurations")


if __name__ == "__main__":
    main()
