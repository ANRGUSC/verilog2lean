# Releasing

For the owner of the repository. Nobody else creates a tag or a release. Nothing here publishes to PyPI: the package is a file
on the release page.

**Proposed version: 0.1.0.** No version was published before, and `lakefile.toml` has said 0.1.0 from the start. Below 1.0
the commands and the names in generated files may still change, and they probably will.

## Before

1. Everything that the release needs is merged into `multi-agent`, and Verify, Clean install and PicoRV32 are green there.
2. Fill in every `PENDING(...)`. This command lists them:

   ```sh
   python3 scripts/release_check.py --final
   ```

3. In `CHANGELOG.md`, replace `(unreleased)` by the date. In `CITATION.cff`, add `date-released`.
4. In `docs/install.md` and `README.md`, remove the paragraph that says that the version is not published.
5. Read `docs/release-notes/0.1.0.md` once more. Is each number under *Tested* from a run that you can link?
6. Merge `multi-agent` into `main`. Wait until the workflows on `main` are green.
7. On GitHub, open *Actions*, *Release check*, *Run workflow*, on `main`. It must pass. It runs the command of step 2 and
   builds the package.
8. Start the *Benchmark* workflow on `main`, with the development set, and compare the totals with the last run.

## Tag and publish

```sh
git switch main && git pull --ff-only
python3 scripts/release_check.py --final --tag v0.1.0
git tag -a v0.1.0 -F docs/release-notes/tag-0.1.0.txt
git push origin v0.1.0
```

The push starts *Release check* and *Clean install* for the tag. Wait until both are green. From *Clean install*, download the artifact `package`. It holds
`verilog2lean-0.1.0-py3-none-any.whl` and `verilog2lean-0.1.0.tar.gz`. Unpack it into `dist`, then publish:

```sh
gh release create v0.1.0 dist/verilog2lean-0.1.0* --title "Verilog2Lean 0.1.0" --notes-file docs/release-notes/0.1.0.md
```

The links in the notes are relative to the repository. On the release page they do not work, so put one line at the top that links to
the file at the tag.

## After

1. On a machine without the tool, follow `docs/install.md` as it stands, with the real address.
2. If you want a DOI, connect the repository to Zenodo before you publish. Then add the DOI to `CITATION.cff` in the next version.
3. Start the next version: change it in `lakefile.toml`, `pyproject.toml`, `CITATION.cff`, `docs/install.md` and
   `.github/workflows/install.yml`, and add an
   `(unreleased)` section to `CHANGELOG.md` and a file in `docs/release-notes`. `scripts/release_check.py` finds a place that you forget.

If something is wrong after publication, do not move the tag. Publish 0.1.1.
