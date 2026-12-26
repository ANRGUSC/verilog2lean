"""The command `verilog2lean`. Each subcommand is a module that also runs as `python3 -m verilog2lean.NAME`."""
import importlib
import sys

COMMANDS = dict(
    translate=("__main__", "translate a design into a Lean model"),
    invariants=("invariants", "find and prove what a model does in every cycle, or show how an assertion fails"),
    interfaces=("interfaces", "check the rules of the standard interfaces of a design"),
    prove=("prove", "prove bounds, constant bits and equations, also from a contract"),
    contract=("contract", "prove that a block with valid and ready passes every word on, in order"),
    compose=("compose", "prove a system of such blocks from the contracts of its blocks"),
    known=("known", "check the wiring, and the agreement of two readings on known inputs"),
    registers=("registers", "check how the registers were lowered"),
    crosscheck=("crosscheck", "compare two independent front ends on the sources of a model"),
    setup=("library", "compile the Lean library for use outside a Lake project"),
    doctor=("doctor", "check the installation and say what to do"),
)


def usage():
    width = max(map(len, COMMANDS))
    rows = "\n".join(f"  {name:{width}}  {says}" for name, (_, says) in COMMANDS.items())
    return ("usage: verilog2lean COMMAND ...\n       verilog2lean FILE... --top TOP --out OUT.lean    (the same as translate)\n"
            f"\n{rows}\n\nverilog2lean COMMAND --help explains a command.")


def main():
    args = sys.argv[1:]
    if not args or args[0] in ("-h", "--help"):
        print(usage())
        sys.exit(0 if args else 2)
    if args[0] == "--version":
        from .library import version
        print(f"verilog2lean {version()}")
        return
    name = args[0]
    module, _ = COMMANDS.get(name, COMMANDS["translate"])
    if name in COMMANDS:
        sys.argv = [f"verilog2lean {name}", *args[1:]]
    if name in ("setup", "doctor") and len(sys.argv) > 1:
        print(f"usage: verilog2lean {name}: {COMMANDS[name][1]}. It takes no arguments.")
        sys.exit(0 if sys.argv[1] in ("-h", "--help") else 2)
    importlib.import_module(f".{module}", __package__).main()


if __name__ == "__main__":
    main()
