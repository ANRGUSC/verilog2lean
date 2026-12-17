"""Closed English syntax for the one-edge assertion language.

Parse one complete rule per line. All port binding and type validation is
performed by the same Interface used to parse the normalized SVA.
"""
import re

from verilog2lean.lower import Unsupported

ID = r"`([A-Za-z_][A-Za-z0-9_]*)`"
VALUE = r"the unsigned ([1-9][0-9]*)-bit value (0|[1-9][0-9]*)"
RULE = re.compile(
    rf"Rule {ID} triggers on every (rising|falling) edge of {ID}"
    rf"(?: when (.+?))?\. At the (triggering|next rising|next falling) edge, {ID} must (.+)\.")


def english(io, props):
    edge = {"posedge": "rising", "negedge": "falling"}[io.edge]

    def condition(name, value, *, effect=False):
        width = io.signal(name)["width"]
        if width == 1:
            return ("be " if effect else "is ") + ("high" if value else "low")
        return ("equal " if effect else "is ") + f"the unsigned {width}-bit value {value}"

    lines = []
    for p in props:
        trigger = f"Rule `{p.label}` triggers on every {edge} edge of `{io.clock}`"
        if p.trigger:
            trigger += " when " + " and ".join(
                f"`{a.name}` {condition(a.name, a.value)}" for a in p.trigger)
        frame = f"next {edge}" if p.following else "triggering"
        if p.mode == "literal":
            effect = condition(p.output, p.rhs, effect=True)
        elif p.mode == "stable":
            effect = "be unchanged from the triggering edge"
        elif p.mode == "past":
            effect = f"equal the value of `{p.rhs}` at the triggering edge"
        elif p.mode == "current":
            effect = f"equal the value of `{p.rhs}` at that same edge"
        else:
            raise Unsupported("unknown consequence mode")
        lines.append(f"{trigger}. At the {frame} edge, `{p.output}` must {effect}.")
    return "\n".join(lines) + "\n"


def _literal(scalar, magnitude):
    if scalar:
        return "1'd1" if scalar == "high" else "1'd0"
    return f"{magnitude[1]}'d{magnitude[2]}"


def _guard(clause):
    m = re.fullmatch(rf"{ID} is (.+)", clause)
    if not m:
        raise Unsupported("invalid condition")
    if m[2] in ("high", "low"):
        rhs = _literal(m[2], None)
    elif val := re.fullmatch(VALUE, m[2]):
        rhs = _literal(None, val)
    else:
        raise Unsupported("expected high, low or an exact unsigned value")
    return f"{m[1]} == {rhs}"


def _consequence(out, clause):
    if clause == "be unchanged from the triggering edge":
        return f"$stable({out})"
    if flag := re.fullmatch(r"be (high|low)", clause):
        rhs = _literal(flag[1], None)
    elif val := re.fullmatch(rf"equal {VALUE}", clause):
        rhs = _literal(None, val)
    elif sig := re.fullmatch(rf"equal the value of {ID} at (the triggering|that same) edge", clause):
        rhs = sig[1] if sig[2] == "that same" else f"$past({sig[1]})"
    else:
        raise Unsupported("unknown requirement")
    return f"{out} == {rhs}"


def parse_english(io, text):
    rules, canonical = [], []
    for n, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        match = RULE.fullmatch(line)
        if not match:
            raise Unsupported(f"expected one complete English rule on line {n}")
        label, edge, clk, clause, frame, out, effect = match.groups()
        if frame not in ("triggering", f"next {edge}"):
            raise Unsupported("changed clock edge within a rule")
        event = {"rising": "posedge", "falling": "negedge"}[edge]
        antecedent = " && ".join(map(_guard, clause.split(" and "))) if clause else "1'b1"
        op = "|->" if frame == "triggering" else "|=>"
        consequence = _consequence(out, effect)
        rules.append(f"{label}: assert property (@({event} {clk}) {antecedent} {op} {consequence});")
        canonical.append(line)
    parsed = io.parse("\n".join(rules))
    if english(io, parsed).splitlines() != canonical:
        raise Unsupported("noncanonical or lossy English input")
    return parsed
