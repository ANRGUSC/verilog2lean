"""Find processes whose simulation order or wakeup differs from synthesis.

Synthesis gives every edge-triggered process the values from before the edge
and evaluates every level-sensitive process completely. A simulator follows the
source literally. Three patterns separate them:

* a blocking assignment in an edge-triggered process, read by other logic
* a level-sensitive process that reads a signal missing from its list, or one that
  `always @*` does not see because only a called function reads it
* a register with an asynchronous set beside a reset. When one of them ends, the
  other acts at once in hardware and at the next event in a simulator. This is only noted.

This scanner reads text, so it can report a harmless case. It then asks for
an explicit reading and never changes the translation."""
import re

TOKEN = re.compile(r"""\\\S+|[A-Za-z_`$][\w$]*|\d*\s*'[sS]?[bodhBODH]\s*[\w?]+|'[01xzXZ]|\d[\w.]*|
                       <<<=|>>>=|===|!==|==\?|!=\?|<<=|>>=|<<<|>>>|\*\*|<=|>=|==|!=|&&|\|\||\+\+|--|->|::|\+:|-:|[-+*/%&|^]=|\S""", re.X)
DECLARE = {"reg", "logic", "integer", "int", "bit", "byte", "wire", "automatic", "static", "localparam", "parameter",
           "genvar", "real", "shortint", "longint", "time", "var", "const"}
SIGNAL = {"input", "output", "inout", "reg", "logic", "wire", "integer", "int", "bit", "byte", "tri", "var", "signed"}
WORDS = DECLARE | SIGNAL | {
    "begin", "end", "if", "else", "case", "casex", "casez", "endcase", "for", "while", "repeat", "forever", "foreach",
    "default", "unique", "unique0", "priority", "posedge", "negedge", "or", "edge", "iff", "inside", "return", "break",
    "continue", "disable", "assert", "assume", "cover", "property", "void", "type", "unsigned", "matches", "do"}


class Unreadable(Exception):
    pass


class Process:
    def __init__(self, tokens, edges, wakes):
        self.t, self.edges, self.wakes = tokens, edges, wakes
        self.blocking, self.other, self.reads, self.local = set(), set(), set(), set()

    def group(self, i, close={"(": ")", "[": "]", "{": "}"}):
        """Index after the bracket that opens at i."""
        want, depth = close[self.t[i]], 0
        for j in range(i, len(self.t)):
            depth += self.t[j] == self.t[i]
            depth -= self.t[j] == want
            if not depth:
                return j + 1
        raise Unreadable

    def use(self, part):
        """Names in an expression, without members, methods and packages."""
        previous = ""
        for k, x in enumerate(part):
            following = part[k+1] if k+1 < len(part) else ""
            if re.match(r"[A-Za-z_\\]", x) and x not in WORDS and previous not in (".", "::") and following != "::":
                if x not in self.assigned_first:
                    self.reads.add(x)
            previous = x

    assigned_first = frozenset()

    def target(self, part, blocking):
        depth = 0
        for k, x in enumerate(part):
            if x == "[":
                depth += 1
                self.use(part[k+1:self.sub(part, k)])
            elif x == "]":
                depth -= 1
            elif not depth and re.match(r"[A-Za-z_\\]", x) and (k == 0 or part[k-1] != "."):
                (self.blocking if blocking else self.other).add(x)
                # A whole variable that is written first carries nothing in.
                if blocking and len(part) == 1 and not self.nested:
                    self.assigned_first = self.assigned_first | {x}

    @staticmethod
    def sub(part, k):
        depth = 0
        for j in range(k, len(part)):
            depth += part[j] == "["
            depth -= part[j] == "]"
            if not depth:
                return j
        return len(part)

    nested = 0

    def simple(self, i):
        depth, op = 0, None
        for j in range(i, len(self.t)):
            x = self.t[j]
            if x in "([{":
                depth += 1
            elif x in ")]}":
                depth -= 1
            elif depth == 0 and x == ";":
                break
            elif depth == 0 and op is None and (x in ("=", "<=", "++", "--") or re.fullmatch(r"(<<<?|>>>?|[-+*/%&|^])=", x)):
                op = j
        else:
            raise Unreadable
        if op is None:
            self.use(self.t[i:j])
        else:
            if self.t[op] != "=" and self.t[op] != "<=":
                self.use(self.t[i:op])
            self.use(self.t[op+1:j])
            self.target(self.t[i:op], self.t[op] != "<=")
        return j + 1

    def statement(self, i):
        x = self.t[i]
        if x == ";":
            return i + 1
        if x in ("unique", "unique0", "priority"):
            return self.statement(i + 1)
        if x == "begin":
            i += 1
            if self.t[i] == ":":
                i += 2
            while self.t[i] != "end":
                i = self.statement(i)
            return i + 3 if self.t[i+1:i+2] == [":"] else i + 1
        if x == "if":
            j = self.group(i + 1)
            self.use(self.t[i+2:j-1])
            self.nested += 1
            i = self.statement(j)
            if self.t[i:i+1] == ["else"]:
                i = self.statement(i + 1)
            self.nested -= 1
            return i
        if x in ("case", "casex", "casez"):
            j = self.group(i + 1)
            self.use(self.t[i+2:j-1])
            i = j + (self.t[j] in ("inside", "matches"))
            self.nested += 1
            while self.t[i] != "endcase":
                depth = choice = 0
                j = i
                while depth or choice or self.t[j] != ":":
                    if self.t[i] == "default" and j == i + 1:
                        break
                    depth += self.t[j] in "([{"
                    depth -= self.t[j] in ")]}"
                    choice += self.t[j] == "?"
                    choice -= self.t[j] == ":" and not depth
                    j += 1
                self.use(self.t[i:j])
                i = self.statement(j + (self.t[j] == ":"))
            self.nested -= 1
            return i + 1
        if x in ("for", "while", "repeat", "foreach"):
            j = self.group(i + 1)
            head = self.t[i+2:j-1]
            if x == "for":
                loop = Process(head + [";"], False, None)
                k = 0
                while k < len(loop.t):
                    if loop.t[k] in DECLARE:
                        k += 1
                        continue
                    k = loop.simple(k)
                self.local |= loop.blocking
                self.reads |= loop.reads - loop.blocking
            else:
                self.use(head)
            self.nested += 1
            i = self.statement(j)
            self.nested -= 1
            return i
        if x == "#":
            return self.statement(self.group(i+1) if self.t[i+1] == "(" else i + 2)
        if x in DECLARE:
            j = i
            while self.t[j] != ";":
                j += 1
            names = [n for n in self.t[i:j] if re.match(r"[A-Za-z_\\]", n) and n not in WORDS]
            self.local |= set(names[:1]) | {b for a, b in zip(self.t[i:j], self.t[i+1:j]) if a == ","}
            return j + 1
        if x in ("fork", "@", "wait", "forever", "do"):
            raise Unreadable
        return self.simple(i)


def scan(text, top):
    """(races, missing, unread modules, set and reset pairs), mostly as lists of (module, name)."""
    text = re.sub(r'//[^\n]*|/\*.*?\*/|\(\*(?!\s*\)).*?\*\)|"(?:[^"\\\n]|\\.)*"', " ", text, flags=re.S)
    text = re.sub(r"`(?:define|undef|timescale|default_nettype|include|resetall|celldefine|endcelldefine)\b(?:[^\n\\]|\\.)*", " ", text, flags=re.S)
    races, missing, unread, pairs = [], [], [], []
    for m in re.finditer(r"\bmodule\s+(?:automatic\s+|static\s+)?([A-Za-z_]\w*)(.*?)\bendmodule\b", text, re.S):
        tokens = TOKEN.findall(m[2])
        found, spans, i = [], [], 0
        while i < len(tokens):
            if tokens[i] not in ("always", "always_ff"):
                i += 1
                continue
            j = i + 1
            if tokens[j:j+1] != ["@"]:
                i += 1
                continue
            p = Process(tokens, False, None)
            try:
                if tokens[j+1] == "*":
                    event, j = ["*"], j + 2
                else:
                    k = p.group(j + 1)
                    event, j = tokens[j+2:k-1], k
                p.event = [x for x in event if x in ("posedge", "negedge")]
                p.edges = "posedge" in event or "negedge" in event
                p.wakes = None if "*" in event else {x for x in event if re.match(r"[A-Za-z_\\]", x)} - WORDS
                end = p.statement(j)
            except (Unreadable, IndexError):
                unread.append(m[1])
                i += 1
                continue
            found.append(p)
            spans.append((i, end))
            i = end
        outside, at = [], 0
        for a, b in spans:
            outside += tokens[at:a]
            at = b
        outside += tokens[at:]
        signals = declared(outside)
        # Text outside processes, without declarations, is where values escape.
        uses = escapes(outside)
        outputs = signals["output"] if m[1] != top else set()
        hidden = functions(m[2])
        for n, p in enumerate(found):
            if p.edges:
                if len(p.event) > 2:
                    pairs += [(m[1], v) for v in sorted((p.blocking | p.other) & signals["all"])]
                if not p.blocking - p.local:
                    continue
                others = set().union(set(), *(q.reads for k, q in enumerate(found) if k != n)) | uses | outputs
                races += [(m[1], v) for v in sorted((p.blocking - p.local) & others & signals["all"])]
            elif p.wakes is not None:
                lost = p.reads - p.wakes - p.local
                missing += [(m[1], v) for v in sorted(lost & signals["all"])]
            else:
                called = set().union(*(hidden[f] for f in p.reads & hidden.keys()))
                missing += [(m[1], v) for v in sorted((called - p.reads - p.blocking) & signals["all"])]
    return races, missing, sorted(set(unread)), pairs


def functions(text):
    """The names in each function body, with those of the functions that it calls, without its own variables."""
    found = {}
    for m in re.finditer(r"\bfunction\b([^;(]*?)([A-Za-z_]\w*)\s*([;(].*?)\bendfunction\b", text, re.S):
        tokens = TOKEN.findall(m[3])
        own = declared(tokens)["all"] | {m[2]}
        found[m[2]] = {x for k, x in enumerate(tokens) if re.match(r"[A-Za-z_\\]", x) and tokens[k-1:k] not in (["."], ["::"])} - WORDS - own
    for _ in found:
        for name in found:
            found[name] = found[name].union(*(found[f] for f in found[name] & found.keys()))
    return found


def declared(tokens):
    """Signals, by a light reading of declarations and port lists."""
    out, kind, depth, state = dict(all=set(), output=set()), None, 0, 0
    for k, x in enumerate(tokens):
        if x in "[(":
            depth += 1
        elif x in "])":
            depth -= 1
            if x == ")":
                kind = None if depth <= 0 else kind
        if x in ("parameter", "localparam", "genvar"):
            kind = None
        elif x in SIGNAL:
            kind = kind if kind == "output" and x != "input" else x
            state = depth
        elif x == ";":
            kind = None
        elif kind and depth == state and re.match(r"[A-Za-z_\\]", x) and x not in WORDS and tokens[k-1] not in ("=", ".", "::"):
            out["all"].add(x)
            if kind == "output":
                out["output"].add(x)
    return out


def escapes(tokens):
    """Names used outside processes, apart from their own declarations."""
    used, statement = set(), []
    for x in tokens + [";"]:
        if x != ";":
            statement.append(x)
            continue
        if statement and statement[0] not in SIGNAL | DECLARE | {"module", "#", "("}:
            used |= {n for n in statement if re.match(r"[A-Za-z_\\]", n)} - WORDS
        elif "=" in statement and statement[0] in ("wire", "logic", "tri"):
            used |= {n for n in statement[statement.index("=")+1:] if re.match(r"[A-Za-z_\\]", n)} - WORDS
        statement = []
    return used
