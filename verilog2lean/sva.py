"""Rewrite simple concurrent assertions as immediate ones.

The open front ends do not read `assert property`. A property with one clock,
fixed or bounded delays and at most one implication only looks back a fixed
number of clock edges. So a few registers and an immediate assertion in the
same place say the same:

  a: assert property (@(posedge clk) disable iff (rst) req |=> ##[0:2] ack);

Each delay register is cleared while the `disable iff` condition holds, and
starts at 0, since no attempt begins before the first edge. Anything else, such
as an unbounded delay, stays as it is, and the front end then refuses it.

One reading is stricter than the standard: a disable condition counts if it holds
at a clock edge, not if it only holds between two edges."""
import re

LIMIT = 64      # Longest delay in clock edges.


class Beyond(Exception):
    """A property outside the supported forms."""


NOISE = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\\n]|\\.)*"', re.S)
TEMPORAL = re.compile(r"##|\|->|\|=>|\[\s*[*=]|\[->|\[\+\]|#-#|#=#|\b(?:throughout|within|intersect|first_match|until\w*|s_\w+"
                      r"|eventually|always|nexttime|not|and|or|if|case|iff|implies|strong|weak|property|sequence|accept_on|reject_on"
                      r"|sync_accept_on|sync_reject_on|matched|triggered|posedge|negedge)\b")
KIND = re.compile(r"(?:(?P<label>[A-Za-z_]\w*)\s*:\s*)?\b(?P<kind>assert|assume|cover|restrict)\s+property\b\s*")


def blank(text):
    """The text with comments and strings replaced by spaces, at the same positions."""
    return NOISE.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), text)


def closing(text, at):
    """Position after the bracket that closes the one at `at`."""
    depth = 0
    for k in range(at, len(text)):
        if text[k] in "([{":
            depth += 1
        elif text[k] in ")]}":
            depth -= 1
            if not depth:
                return k+1
    raise Beyond("unbalanced brackets")


def split(text, mark):
    """Split at a mark outside all brackets."""
    out, start, k = [], 0, 0
    while k < len(text):
        if text[k] in "([{":
            k = closing(text, k)
            continue
        if text.startswith(mark, k):
            out.append(text[start:k])
            k += len(mark)
            start = k
            continue
        k += 1
    return out + [text[start:]]


def bare(text):
    text = text.strip()
    while text.startswith("(") and closing(text, 0) == len(text):
        text = text[1:-1].strip()
    return text


class Writer:
    """Registers and assertions for one property."""
    def __init__(self, tag, clock, disable):
        self.tag, self.clock, self.disable = tag, clock, disable
        self.count, self.lines = 0, []

    def register(self, value, width="1", clear="1'b0"):
        """A register that takes the value at each edge. Without `clear` it ignores the disable condition."""
        name = f"{self.tag}_{self.count}"
        self.count += 1
        size = "" if width == "1" else f"[{width}-1:0] "
        if clear is None:
            self.lines.append(f"reg {size}{name}; always @({self.clock}) {name} <= {value};")
        else:
            held = f"({self.disable}) ? {clear} : " if self.disable else ""
            self.lines.append(f"reg {size}{name} = {clear}; always @({self.clock}) {name} <= {held}(({value}) != 0);")
        return name

    def delay(self, value, n):
        for _ in range(n):
            value = self.register(value)
        return value

    def boolean(self, text):
        """An expression, with sampled value functions replaced by registers."""
        text = bare(text)
        if not text:
            raise Beyond("empty expression")
        out, k = "", 0
        for m in re.finditer(r"\$(past|rose|fell|stable|changed|sampled)\b\s*", text):
            if m.start() < k:
                continue
            if m.end() >= len(text) or text[m.end()] != "(":
                raise Beyond("sampled value function without arguments")
            end = closing(text, m.end())
            args = split(text[m.end()+1:end-1], ",")
            value = self.boolean(args[0])
            if m[1] == "sampled":
                new = f"({value})"
            else:
                n = 1
                if len(args) > 1:
                    if m[1] != "past" or len(args) > 2 or not re.fullmatch(r"\s*\d+\s*", args[1]) or not 0 < int(args[1]) <= LIMIT:
                        raise Beyond("sampled value function with a gate or clock")
                    n = int(args[1])
                before = value
                for _ in range(n):
                    before = self.register(before, f"$bits({value})", None)
                bit = lambda v: f"(({v}) & 1'b1) != 0"
                new = {"past": before, "stable": f"({before} == ({value}))", "changed": f"({before} != ({value}))",
                       "rose": f"({bit(value)} && !({bit(before)}))", "fell": f"(!({bit(value)}) && {bit(before)})"}[m[1]]
            out += text[k:m.start()] + new
            k = end
        out += text[k:]
        if TEMPORAL.search(out):
            raise Beyond("operator " + TEMPORAL.search(out)[0])
        return out

    def steps(self, text):
        """A sequence as [(least delay, most delay, expression)]."""
        text = bare(text)
        out = []
        parts = split(text, "##")
        for k, part in enumerate(parts):
            low = high = 0
            if k:
                m = re.match(r"\s*(?:(\d+)\b|\[\s*(\d+)\s*:\s*(\d+)\s*\])", part)
                if not m:
                    raise Beyond("delay that is not a bounded number")
                low, high = (int(m[1]),)*2 if m[1] else (int(m[2]), int(m[3]))
                part = part[m.end():]
                if low > high or high > LIMIT:
                    raise Beyond("long delay")
            elif not part.strip() and len(parts) > 1:
                part = "1'b1"       # A sequence that starts with a delay.
            m = re.fullmatch(r"(.*)\[\s*\*\s*(\d+)\s*\]\s*", part, re.S)
            times = 1
            if m:
                part, times = m[1], int(m[2])
                if not 0 < times <= LIMIT:
                    raise Beyond("repetition count")
            inner = bare(part)
            if split(inner, "##")[1:]:
                nested = self.steps(inner)
                if times > 1:
                    raise Beyond("repeated sequence")
                first = nested[0]
                out += [(low + first[0], high + first[1], first[2])] + nested[1:]
                continue
            value = self.boolean(part)
            out.append((low, high, value))
            out += [(1, 1, value)]*(times-1)
        return out

    def matches(self, steps):
        """Condition that some match of a sequence ends now."""
        now = None
        for low, high, value in steps:
            if now is None and not high:
                now = value
                continue
            ways, late = [], self.delay(now or "1'b1", low)
            for d in range(low, high+1):
                ways.append(f"({late})")
                if d < high:
                    late = self.register(late)
            now = f"({' || '.join(ways)}) && ({value})"
        return now

    def holds(self, begun, steps):
        """Condition that no obligation of a sequence that began at `begun` fails now."""
        checks = []
        for k, (low, high, value) in enumerate(steps):
            late = self.delay(begun, low)
            if low == high:
                checks.append(f"(!({late}) || ({value}))")
                begun = f"({late}) && ({value})"
                continue
            if k+1 < len(steps):
                raise Beyond("a range before the end of the right side")
            for _ in range(low, high):
                late = self.register(f"({late}) && !({value})")
            checks.append(f"(!({late}) || ({value}))")
        return " && ".join(checks)


def rewrite(spec, kind, label, tag, clock, disable):
    """Immediate form of one property."""
    spec = bare(spec)
    if spec.startswith("@"):
        m = re.match(r"@\s*", spec)
        if spec[m.end():m.end()+1] == "(":
            end = closing(spec, m.end())
            clock, spec = spec[m.end()+1:end-1].strip(), spec[end:].strip()
        else:
            raise Beyond("named clocking event")
    if not clock or not re.fullmatch(r"(?:posedge|negedge)\s+[A-Za-z_][\w.$]*", clock):
        raise Beyond("property without a single clock edge")
    m = re.match(r"disable\s+iff\s*(?=\()", spec)
    if m:
        end = closing(spec, m.end())
        disable, spec = spec[m.end():end], spec[end:]
        if TEMPORAL.search(disable):
            raise Beyond("disable condition")
    spec = bare(spec)
    w = Writer(tag, clock, disable)
    parts, follow = split(spec, "|->"), 0
    if len(parts) == 1:
        parts, follow = split(spec, "|=>"), 1
    if len(parts) > 2 or len(parts) == 2 and (split(parts[1], "|->")[1:] or split(parts[1], "|=>")[1:]
                                              or split(parts[0], "|=>")[1:]):
        raise Beyond("several implications")
    if len(parts) == 2:
        begun = w.matches(w.steps(parts[0]))
        good = w.holds(w.delay(begun, follow), w.steps(parts[1]))
    else:
        steps = w.steps(parts[0])
        good = steps[0][2] if len(steps) == 1 and steps[0][:2] == (0, 0) else w.holds("1'b1", steps)
    name = f"{label}: " if label else ""
    guard = f"if (!({disable})) " if disable else ""
    word = "assert" if kind == "assert" else "assume"
    return " ".join(w.lines + [f"always @({clock}) begin {guard}{name}{word} ({good}); end"])


def action(clean, at):
    """Position after the optional action block that ends a concurrent assertion."""
    def statement(k):
        k += len(clean[k:]) - len(clean[k:].lstrip())
        if re.match(r"begin\b", clean[k:]):
            depth = 0
            for m in re.finditer(r"\b(begin|end)\b", clean[k:]):
                depth += 1 if m[1] == "begin" else -1
                if not depth:
                    return k + m.end()
            raise Beyond("action block")
        end = clean.find(";", k)
        if end < 0:
            raise Beyond("missing semicolon")
        return end+1
    k = at + len(clean[at:]) - len(clean[at:].lstrip())
    if clean[k:k+1] == ";":
        return k+1
    if not re.match(r"else\b", clean[k:]):
        k = statement(k)
        k += len(clean[k:]) - len(clean[k:].lstrip())
        if not re.match(r"else\b", clean[k:]):
            return k
    return statement(k+4)


def substitute(body, formals, actuals):
    if len(formals) != len(actuals):
        raise Beyond("arguments of a property")
    table = dict(zip(formals, actuals))
    return re.sub(r"(?<![\w.$])[A-Za-z_]\w*", lambda m: f"({table[m[0]].strip()})" if m[0] in table else m[0], body)


def convert(text):
    """The text with supported concurrent assertions rewritten, and a list of (line, old, new).
    Lines keep their numbers."""
    clean = blank(text)
    if not re.search(r"\b(?:assert|assume|restrict)\s+property\b", clean):
        return text, []
    edits, notes = [], []
    for module in re.finditer(r"\bmodule\b.*?\bendmodule\b", clean, re.S):
        at, body = module.start(), module[0]
        named, clock, disable = {}, None, None
        for m in re.finditer(r"\b(property|sequence)\s+([A-Za-z_]\w*)\s*(\([^;]*?\))?\s*;(.*?)\bend\1\b(?:\s*:\s*\w+)?", body, re.S):
            formals = [x.split("=")[0].split()[-1] for x in m[3][1:-1].split(",") if x.strip()] if m[3] else []
            named[m[2]] = (formals, m[4].strip().rstrip(";").strip())
            edits.append((at+m.start(), at+m.end(), ""))
        m = re.search(r"\bdefault\s+clocking\b\s*\w*\s*@\s*\(([^)]*)\)\s*;(.*?)\bendclocking\b(?:\s*:\s*\w+)?", body, re.S)
        if m and not m[2].strip():
            clock = m[1].strip()
            edits.append((at+m.start(), at+m.end(), ""))
        m = re.search(r"\bdefault\s+disable\s+iff\b\s*([^;]*);", body)
        if m:
            disable = f"({m[1].strip()})"
            edits.append((at+m.start(), at+m.end(), ""))
        def spelled(spec, depth=0):
            if depth > 8:
                raise Beyond("recursive property")
            out, k = "", 0
            for m in re.finditer(r"(?<![\w.$])([A-Za-z_]\w*)\b", spec):
                if m.start() < k or m[1] not in named:
                    continue
                formals, inner = named[m[1]]
                end, actuals = m.end(), []
                if formals:
                    rest = spec[end:]
                    if not rest.lstrip().startswith("("):
                        raise Beyond("arguments of a property")
                    start = end + len(rest) - len(rest.lstrip())
                    end = closing(spec, start)
                    actuals = split(spec[start+1:end-1], ",")
                inner = spelled(substitute(inner, formals, actuals), depth+1)
                whole = bare(spec) == bare(spec[m.start():end])
                out += spec[k:m.start()] + (inner if whole else f"({inner})")
                k = end
            return out + spec[k:]
        for n, m in enumerate(KIND.finditer(body)):
            try:
                if body[m.end():m.end()+1] != "(":
                    raise Beyond("property without brackets")
                end = closing(body, m.end())
                stop = action(body, end)
                if m["kind"] == "cover":
                    new = ""
                else:
                    line = text.count("\n", 0, at+m.start()) + 1
                    new = rewrite(spelled(body[m.end()+1:end-1]), m["kind"], m["label"], f"sva_{line}_{n}", clock, disable)
            except Beyond as e:
                # Leave all as it is, so that the front end refuses it.
                notes.append(dict(line=text.count("\n", 0, at+m.start()) + 1, refused=str(e)))
                continue
            old = body[m.start():stop]
            edits.append((at+m.start(), at+stop, " ".join(new.split())))
            if new:
                notes.append(dict(line=text.count("\n", 0, at+m.start()) + 1, source=" ".join(old.split())[:400]))
    out, k = "", 0
    for start, stop, new in sorted(edits):
        if start < k:
            continue
        out += text[k:start] + new + "\n"*text.count("\n", start, stop)
        k = stop
    return out + text[k:], notes
