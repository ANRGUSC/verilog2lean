import argparse
import io
import json
import os
from contextlib import redirect_stderr
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from bench import corpus, proofs, run, shards

ROOT = Path(__file__).resolve().parents[1]


def graded(n):
    """Rows as bench.run and bench.proofs make them, of every kind."""
    first, second = [], []
    for i in range(n):
        d = dict(id=f"a/b:m{i}", file=f"a__b/m{i}.v")
        grade = ("accepted", "refused", "not elaborated by the reference", "harness error", "accepted")[i % 5]
        row = dict(d, grade=grade, relaxations=["x"]*(i % 2))
        if grade == "accepted":
            row.update(front_end=("yosys", "slang")[i % 2], simulation=dict(status=("agree", "mismatch")[i % 3 == 0]))
        first.append(row)
        kind = ("proved", "combinational", "time limit", "behaviour only")[i % 4]
        row = dict(d, grade=kind)
        if kind in ("proved", "behaviour only"):
            row.update(invariants=i, assertions=i % 3, open_assertions=1, failures=2, checked_failures=1, visible=9, visible_caught=i % 9,
                       faults=12, caught=i % 9, rules=7, rules_proved=i % 5, rules_checked=1, interfaces=["stream", "lite"][:i % 3])
        second.append(row)
    return first, second


class Shards(unittest.TestCase):
    def summary(self, rows, track, shard, total):
        counts = run.totals(rows) if track == "translate" else proofs.totals([dict(r) for r in rows], track)
        return shards.rates(dict(split="development", run=dict(track=track, shard=shard[0], shards=shard[1], designs=total), **counts))

    def test_the_parts_add_up_to_the_whole(self):
        first, second = graded(47)
        for rows, track in ((first, "translate"), (second, "faults"), (second, "rules"), (second, "formal")):
            for n in (1, 3, 8):
                whole = self.summary(rows, track, (1, 1), len(rows))
                parts = [self.summary(rows[i-1::n], track, (i, n), len(rows)) for i in range(1, n+1)]
                merged = shards.merge(parts[::-1])
                for s in (whole, merged):
                    del s["run"]
                self.assertEqual(merged, whole)

    def test_incomplete_or_mixed_shards_are_refused(self):
        rows, _ = graded(20)
        parts = [self.summary(rows[i-1::4], "translate", (i, 4), 20) for i in range(1, 5)]
        other = dict(parts[1], run=dict(parts[1]["run"], designs=21))
        short = dict(parts[1], modules=1)
        for bad in (parts[1:], parts + parts[:1], [parts[0], other, *parts[2:]], [parts[0], short, *parts[2:]]):
            with self.assertRaises(ValueError):
                shards.merge(bad)

    def test_notation(self):
        self.assertEqual(shards.part("3/8"), (3, 8))
        for bad in ("0/3", "4/3", "1", "a/2"):
            with self.assertRaises(argparse.ArgumentTypeError):
                shards.part(bad)


class Sealed(unittest.TestCase):
    def test_only_a_deliberate_run_on_all_modules_passes(self):
        yes = ["--confirm", "score-heldout-4"]
        def allowed(split, *rest):
            parser = argparse.ArgumentParser()
            parser.add_argument("--split")
            parser.add_argument("--simulate", type=int, default=1)
            parser.add_argument("--offset", type=int, default=0)
            shards.arguments(parser)
            try:
                with redirect_stderr(io.StringIO()):
                    shards.guard(parser, parser.parse_args(["--split", split, *rest]))
                return True
            except SystemExit:
                return False
        self.assertTrue(allowed("heldout-4", *yes, "--shard", "2/3"))
        for rest in ([], ["--confirm", "yes"], [*yes, "--only", "x"], [*yes, "--every", "2"], [*yes, "--offset", "1"], [*yes, "--simulate", "4"], [*yes, "--shard", "1/888"]):
            self.assertFalse(allowed("heldout-4", *rest), rest)
        for split in ("heldout", "heldout-2", "heldout-3", "development"):
            self.assertTrue(allowed(split, "--only", "x", "--every", "2"))

    def shown(self, split, modules, uploaded=False, **env):
        """Everything that a run of a broken corpus prints or leaves behind."""
        with TemporaryDirectory() as tmp:
            root, out = Path(tmp)/"rtl", Path(tmp)/"out"
            (root/"secret").mkdir(parents=True)
            out.mkdir()
            (root/"secret/hidden.v").write_text("module hidden(input a, output y); assign y = a; endmodule\n")
            design = dict(id="secret:hidden", repo="secret", top="hidden", file="secret/hidden.v", lines=1, split=split,
                          files=["secret/hidden.v"], incdirs=[])
            if modules == "broken":
                design["files"] = None      # An error inside the worker.
            if modules == "missing":
                design["file"] = design["files"] = "secret/gone.v"  # An error in the main process.
            (out/"corpus.json").write_text(json.dumps([design]))
            shown = ""
            for tool, *extra in (("run", "--simulate", "1"), ("proofs", "--formal"), ("proofs",)):
                p = subprocess.run([sys.executable, "-m", f"bench.{tool}", "--root", str(root), "--split", split, "--corpus",
                                    str(out/"corpus.json"), "--confirm", "score-heldout-4", *extra], cwd=ROOT, capture_output=True, text=True, env=dict(os.environ, **env))
                shown += p.stdout + p.stderr
            files = [f for f in Path(tmp).rglob("*") if f.is_file() and root not in f.parents and f.name != "corpus.json"]
            if uploaded:        # The workflow takes these alone.
                files = [f for f in out.glob("*.json") if f.name != "corpus.json"]
            return shown + "".join(f"{f.name}\n{f.read_text(errors='replace')}" for f in files)

    def test_no_name_of_a_sealed_design_gets_out(self):
        for modules in ("good", "broken", "missing"):
            text = self.shown("heldout-4", modules)
            self.assertIn("grades", text)
            for word in ("hidden", "secret", "gone", "Traceback"):
                self.assertNotIn(word, text, modules)
        self.assertIn("hidden", self.shown("heldout-3", "broken"))      # The check itself can fail.

    def test_a_public_run_names_no_design(self):
        """Rows of open splits stay on the machine. The log of a public run and what it uploads hold totals only."""
        for modules in ("good", "broken", "missing"):
            text = self.shown("heldout-3", modules, uploaded=True, V2L_PUBLIC="1")
            for word in ("hidden", "secret", "gone", "Traceback"):
                self.assertNotIn(word, text, modules)
        flow = (ROOT/".github/workflows/benchmark.yml").read_text()
        self.assertIn("V2L_PUBLIC: '1'", flow)
        self.assertNotIn("jsonl", flow)
        self.assertIn("            build/bench/*.json\n            !build/bench/corpus.json\n", flow)


class Corpus(unittest.TestCase):
    def test_old_milestones_keep_their_hashes(self):
        data = json.loads(corpus.PROJECTS.read_text())
        self.assertEqual([data[k][:8] for k in ("manifest_sha256", "manifest_2_sha256", "manifest_3_sha256")],
                         ["e505fca0", "3c110601", "776df7cf"])
        self.assertEqual(set(corpus.MILESTONES), {k for k in data if k.startswith("manifest")})
        sealed = {p["family"] for p in data["projects"] if p["split"] in corpus.SEALED}
        self.assertFalse(sealed & {p["family"] for p in data["projects"] if p["split"] not in corpus.SEALED})

    def test_an_edited_copy_from_another_family_is_found(self):
        body = "module NAME(input clk, input [7:0] a, b, output reg [7:0] q);\n" + "".join(
            f"wire [7:0] t{i} = (a + b) ^ {{b, a}} >> {i};\nalways @(posedge clk) if (a[{i%8}]) q <= t{i} & {i};\n" for i in range(12)) + "endmodule\n"
        with TemporaryDirectory() as tmp:
            for repo, text in (("x/old", body.replace("NAME", "m")), ("y/copy", "// Changed\n" + body.replace("NAME", "renamed")),
                               ("z/own", "module own(input [3:0] c, d, output e); assign e = c == d; endmodule")):
                where = Path(tmp)/corpus.folder(repo)
                where.mkdir()
                (where/"m.v").write_text(text)
            projects = [dict(repo="x/old", family="x", split="development"), dict(repo="y/copy", family="y"), dict(repo="z/own", family="z")]
            found, _ = corpus.near_copies(Path(tmp), projects, projects[1:])
            self.assertEqual({r: len(v) for r, v in found.items() if v}, {"y/copy": 1})


if __name__ == "__main__":
    unittest.main()
