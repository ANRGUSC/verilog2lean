"""The script that runs the documents, the links in them, and the versions that they name."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
import docs  # noqa: E402
import release_check  # noqa: E402


class Runner(unittest.TestCase):
    def run_text(self, text, **more):
        with TemporaryDirectory() as tmp:
            path, lines = Path(tmp)/"page.md", []
            path.write_text(text)
            work = Path(tmp)/"work"
            work.mkdir()
            return docs.perform(path, work, say=lines.append, **more), "\n".join(lines)

    def test_a_session_keeps_its_variables_and_directory(self):
        count, _ = self.run_text("<!-- file: a/x.txt -->\n```\nhello\n```\n```sh\ncd a\nexport WORD='two words'\n```\n"
                                 "```sh\necho $WORD\ncat x.txt\n```\n```text\ntwo words\nhello\n```\n")
        self.assertEqual((count["run"], count["compared"], count["file"]), (2, 1, 1))

    def test_wrong_output_fails(self):
        for text in ("```sh\necho one; echo two; echo three\n```\n```text\none\nthree\n```\n",     # A gap without dots.
                     "```sh\necho one; echo two\n```\n```text\ntwo\n...\none\n```\n",
                     "```sh\necho 12\n```\n```text\n13\n```\n"):
            with self.assertRaisesRegex(SystemExit, "does not have this line"):
                self.run_text(text)
        self.run_text("```sh\necho one; echo two; echo three\n```\n```text\none\n...\nthree\n```\n")
        self.run_text("```sh\necho sample 12\n```\n<!-- numbers may differ -->\n```text\nsample 9\n```\n")

    def test_a_failing_command_fails(self):
        for text in ("```sh\nfalse\necho later\n```\n", "```sh\nfalse | cat\n```\n", "<!-- exit: 1 -->\n```sh\ntrue\n```\n"):
            with self.assertRaisesRegex(SystemExit, "exit code"):
                self.run_text(text)
        self.run_text("<!-- exit: 3 -->\n```sh\nexit 3\n```\n")

    def test_no_block_is_skipped_in_silence(self):
        with self.assertRaisesRegex(SystemExit, "neither run"):
            self.run_text("```bash\ntrue\n```\n")
        _, said = self.run_text("<!-- shown -->\n```bash\ntrue\n```\n")
        self.assertIn("only shown", said)
        with self.assertRaisesRegex(SystemExit, "nothing to replace"):
            self.run_text("```sh\ntrue\n```\n", replace=[("absent", "x")])
        with self.assertRaisesRegex(SystemExit, "no block below"):
            self.run_text("# A\n```sh\ntrue\n```\n", sections=["B"])

    def test_sections(self):
        count, _ = self.run_text("## A\n```sh\nfalse\n```\n## B\n### C\n```sh\ntrue\n```\n", sections=["B"])
        self.assertEqual(count["run"], 1)


class Pages(unittest.TestCase):
    def test_tutorials_run_as_a_whole(self):
        pages = [p for p in sorted((ROOT/"docs/tutorials").glob("[1-9]*.md")) if release_check.PENDING not in p.read_text()]
        self.assertGreaterEqual(len(pages), 5)
        for path in pages:
            steps = docs.plan(docs.blocks(path.read_text()), path.name)
            self.assertNotIn("shown", [kind for kind, *_ in steps], path.name)
            self.assertTrue(any(outputs for _, _, outputs in steps), path.name)

    def test_links_lead_somewhere(self):
        listed = subprocess.run(["git", "ls-files", "*.md"], cwd=ROOT, capture_output=True, text=True)
        pages = [ROOT/x for x in listed.stdout.split()] or list(ROOT.glob("docs/**/*.md"))
        slug = lambda title: re.sub(r"[^\w\- ]", "", title.replace("`", "").lower()).strip().replace(" ", "-")
        for page in pages:
            if not page.exists():
                continue
            text = re.sub(r"^```.*?^```", "", page.read_text(), flags=re.S | re.M)
            for target in re.findall(r"\]\(([^)\s]+)\)", text):
                if re.match(r"[a-z]+:", target):
                    continue
                name, _, anchor = target.partition("#")
                goal = (page.parent/name).resolve() if name else page
                self.assertTrue(goal.exists(), f"{page.relative_to(ROOT)}: {target}")
                if anchor and goal.suffix == ".md":
                    titles = {slug(x) for x in re.findall(r"^#+ (.*)$", goal.read_text(), re.M)}
                    self.assertIn(anchor, titles, f"{page.relative_to(ROOT)}: {target}")


class Release(unittest.TestCase):
    def test_versions_agree(self):
        self.assertEqual(release_check.differences()[1], [])

    def test_a_forgotten_version_is_found(self):
        names = ("lakefile.toml", "lean-toolchain", "pyproject.toml", "CITATION.cff", "CHANGELOG.md", "docs", ".github")
        with TemporaryDirectory() as tmp:
            for name in names:
                (shutil.copytree if (ROOT/name).is_dir() else shutil.copy)(ROOT/name, Path(tmp)/name)
            path = Path(tmp)/"lakefile.toml"
            path.write_text(re.sub(r'version = ".*"', 'version = "9.9.9"', path.read_text()))
            (Path(tmp)/"lean-toolchain").write_text("leanprover/lean4:v4.0.0\n")
            wrong = "\n".join(release_check.differences(Path(tmp))[1])
            for place in ("pyproject.toml", "CITATION.cff", "CHANGELOG.md", "docs/release-notes", "docs/install.md", "Lean version"):
                self.assertIn(place, wrong)

    def test_a_place_to_fill_in_stops_only_a_release(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            subprocess.run(["git", "init", "-q", tmp], check=True)
            (root/"CHANGELOG.md").write_text("## 0.1.0 (2026-01-01)\n")
            (root/"notes.md").write_text("one\n" + release_check.PENDING + "V9): a number\n")
            subprocess.run(["git", "add", "."], cwd=tmp, check=True)
            self.assertEqual(release_check.pending(root), ["notes.md:2: " + release_check.PENDING + "V9): a number"])
            for final, code in (([], 0), (["--final"], 1)):
                with patch.object(release_check, "pending", lambda: ["here"]), patch.object(sys, "argv", ["x", *final]), \
                        patch("builtins.print"), self.assertRaises(SystemExit) as end:
                    release_check.main()
                self.assertEqual(end.exception.code, code)

    def test_every_script_of_the_workflow_is_in_the_regression_suite(self):
        workflow = (ROOT/".github/workflows/verify.yml").read_text()
        suite = (ROOT/"scripts/regress.sh").read_text()
        for name in re.findall(r"(?:bash|-m) ([\w./]+)", workflow):
            if name not in ("scripts/regress.sh", "venv"):
                self.assertIn(name, suite)

    def test_every_test_is_described(self):
        page = (ROOT/"docs/regression.md").read_text()
        for path in [*ROOT.glob("tests/test_*.py"), *ROOT.glob("*/test_*.py")]:
            self.assertIn(path.relative_to(ROOT).as_posix(), page)


if __name__ == "__main__":
    unittest.main()
