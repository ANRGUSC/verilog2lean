"""Writes that the Yosys Verilog parser is known to misplace, read from its own syntax tree.

The tree comes from `read_verilog -dump_ast1`, so macros, includes and conditional text are settled
and nothing is computed yet. The rules are wider than the errors: they also name some writes that Yosys
reads correctly. Another front end then reads the source."""
import re

LINE = re.compile(r"^( *)(ATTR|AST_\w+)(?: <([^>]*)>)?(?: \[0x[0-9a-f]+\])?(?: str='([^']*)')?(.*)$")


class Node:
    __slots__ = "kind", "place", "name", "rest", "kids"

    def __init__(self, kind, place, name, rest):
        self.kind, self.place, self.name, self.rest, self.kids = kind, place, (name or "").removeprefix("\\"), rest, []

    def walk(self):
        todo = [self]
        while todo:
            node = todo.pop()
            yield node
            todo += reversed(node.kids)


def modules(dump):
    """The trees of a dump, one for each module and package."""
    trees, stack = [], []
    for line in dump:
        m = LINE.match(line)
        if not m:
            continue
        depth, node = len(m[1]), Node(m[2], m[3], m[4], m[5])
        while stack and stack[-1][0] >= depth:
            stack.pop()
        if not stack:
            trees.append(node)
        elif stack[-1][1].kind != "ATTR" and node.kind != "ATTR":
            stack[-1][1].kids.append(node)
        stack.append((depth, node))
    return trees


def used(trees, top):
    """The modules below the top. All of them, if a `bind` can add instances."""
    if any(n.kind == "AST_BIND" for t in trees for n in t.walk()):
        return trees
    bodies = {t.name.removeprefix("$abstract\\"): t for t in trees}
    seen, todo = [], [top, *(t.name for t in trees if t.kind != "AST_MODULE")]
    while todo:
        name = todo.pop()
        if name in bodies:
            seen.append(tree := bodies.pop(name))
            todo += [n.name for n in tree.walk() if n.kind == "AST_CELLTYPE"]
    return seen


def selects(node):
    """The selects of an identifier. Each is a range with one or two bounds."""
    return [r for kid in node.kids for r in (kid.kids if kid.kind == "AST_MULTIRANGE" else [kid] if kid.kind == "AST_RANGE" else [])]


def value(node):
    m = re.search(r"\bint=(-?\d+)", node.rest)
    return (int(m[1]) if m else 0) if node.kind == "AST_CONSTANT" else None


def downward(node, types):
    """Whether a type is surely one vector [high:low], or one bit."""
    if node.kind == "AST_WIRETYPE":
        found = types.get(node.name, [])
        return bool(found) and all(downward(x, {}) for x in found)
    if node.kind != "AST_RANGE" or len(node.kids) != 2:
        return False
    left, right = map(value, node.kids)
    return right == 0 if left is None else right is not None and left >= right


def suspicious(tree):
    """The first write in a module that Yosys may misplace, as (error, place), or None."""
    memories, vectors, types, constants = {}, {}, {}, set()
    for n in tree.walk():
        if n.kind == "AST_MEMORY":
            shape = [k for k in n.kids if k.kind in ("AST_RANGE", "AST_MULTIRANGE", "AST_WIRETYPE")]
            count = len(shape[-1].kids) if shape[-1].kind == "AST_MULTIRANGE" else 1
            memories.setdefault(n.name, []).append((count, shape[0]))
        elif n.kind == "AST_WIRE" and n.name:
            vectors.setdefault(n.name, []).extend([k for k in n.kids if k.kind in ("AST_RANGE", "AST_MULTIRANGE", "AST_WIRETYPE")][:1])
        elif n.kind == "AST_TYPEDEF":
            shape = [k for k in n.kids[0].kids if k.kind in ("AST_RANGE", "AST_MULTIRANGE", "AST_WIRETYPE")] if n.kids[0].kind == "AST_WIRE" else []
            types.setdefault(n.name, []).append(shape[0] if len(shape) == 1 else n.kids[0])
        elif n.kind in ("AST_PARAMETER", "AST_LOCALPARAM", "AST_GENVAR", "AST_ENUM_ITEM"):
            constants.add(n.name)
    constants -= vectors.keys() | memories.keys()

    def varies(node, loops):
        """Whether an index may depend on a signal. The variable of a `for` loop does not: Yosys unrolls it first."""
        return any(n.kind == "AST_IDENTIFIER" and n.name not in constants and n.name not in loops
                   or n.kind == "AST_FCALL" and not n.name.startswith("$") for n in node.walk())

    def target(node, loops, joined):
        if node.kind == "AST_CONCAT":
            joined = True
        if node.kind != "AST_IDENTIFIER":
            for kid in node.kids:
                if found := target(kid, loops, joined):
                    return found
            return None
        cuts, name = selects(node), node.name.rsplit(".", 1)[-1]
        where = f"{node.place}: {node.name}"
        if joined and any(varies(r, loops) for r in cuts):
            return f"drops a write to a chosen place inside a concatenation ({where})"
        for count, shape in memories.get(name, ()):
            if len(cuts) > count:
                if not downward(shape, types):
                    return f"writes to a part of a memory word [0:n] from the wrong end ({where})"
                if any(varies(r, loops) for r in cuts[count:]):
                    return f"may drop a write to a chosen part of a memory word ({where})"
        if name in memories or not cuts or not varies(cuts[-1], loops):
            return None
        if "." in node.name or name not in vectors:
            return f"may misplace a write to a chosen place in a member ({where})"
        if len(cuts[-1].kids) == 2 and len(cuts) == 1 and not all(downward(x, types) for x in vectors[name]):
            return f"may misplace a write to a chosen part of a vector [0:n] ({where})"
        return None

    todo = [(tree, frozenset())]
    while todo:
        node, loops = todo.pop()
        if node.kind in ("AST_FOR", "AST_GENFOR"):
            loops = loops | {node.kids[0].kids[0].name}
        ends = node.kids[:1] if node.kind.startswith("AST_ASSIGN") else node.kids if node.kind == "AST_TCALL" and node.name[:1] != "$" else []
        for end in ends:
            if found := target(end, loops, False):
                return found
        todo += [(kid, loops) for kid in reversed(node.kids)]
    return None


def written(trees):
    """The kinds and places of the sums, differences and products in the source. The parser makes more
    of them for selects such as `[i -: 4]`, and gives them the place of the range."""
    nodes = [n for tree in trees for n in tree.walk()]
    ranges = {n.place for n in nodes if n.kind == "AST_RANGE"}
    return {(n.kind[4:].lower(), n.place) for n in nodes if n.kind in ("AST_ADD", "AST_SUB", "AST_MUL") and n.place not in ranges}


def misplaced(trees, top):
    """The first write below the top that Yosys may misplace, or None."""
    return next((x for tree in used(trees, top) if (x := suspicious(tree))), None)
