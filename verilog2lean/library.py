"""Find the compiled Lean library that generated files import.

It can come from four places. The first that exists is used:

1. the directory in VERILOG2LEAN_LIBRARY,
2. the Lake project around the current directory: this repository, or a project
   that requires it in its lakefile,
3. the repository checkout that holds this Python package,
4. the user's cache, where `verilog2lean setup` builds the copy of the Lean
   sources that comes with the installed package.

Lean refuses compiled files of another Lean version. So the version that the
library's own project pins also applies to every file checked against it."""
from dataclasses import dataclass
import functools
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib

from .expr import Unsupported

NAME = "Verilog2Lean"
COMPILED = Path(".lake/build/lib/lean")


def sources():
    """The directory with the Lean sources that belong to this Python code."""
    bundled = Path(__file__).with_name("leanlib")
    return bundled if (bundled/"lakefile.toml").exists() else Path(__file__).resolve().parents[1]


def version():
    return tomllib.loads((sources()/"lakefile.toml").read_text())["version"]


def files(root):
    return [f"{NAME}.lean", *sorted(p.relative_to(root).as_posix() for p in (root/NAME).rglob("*.lean"))]


@functools.lru_cache(maxsize=None)
def fingerprint(root):
    """A hash of the library sources below a directory, or None without them."""
    if not (root/f"{NAME}.lean").exists():
        return None
    h = hashlib.sha256()
    for name in files(root):
        h.update(name.encode() + b"\0" + hashlib.sha256((root/name).read_bytes()).digest())
    return h.hexdigest()


def pin(root):
    path = root/"lean-toolchain"
    return path.read_text().strip() if path.exists() else None


def cache():
    base = os.environ.get("VERILOG2LEAN_CACHE") or Path(os.environ.get("XDG_CACHE_HOME") or "~/.cache").expanduser()/"verilog2lean"
    root = sources()
    key = hashlib.sha256(f"{fingerprint(root)} {pin(root)}".encode()).hexdigest()[:12]
    return Path(base).absolute()/f"{version()}-{key}"


@dataclass(frozen=True)
class Library:
    place: str
    root: Path          # The directory with the library sources.
    path: Path          # The directory with the compiled library.
    toolchain: str | None

    def same_sources(self):
        """Whether the compiled library belongs to this Python code. None if its sources are not there."""
        other = fingerprint(self.root)
        return None if other is None else other == fingerprint(sources())


def compiled(place, root, project=None):
    path = root/COMPILED
    if (path/f"{NAME}.olean").exists():
        return Library(place, root, path.absolute(), pin(project or root))
    return None


def around(folder):
    """The library of the innermost Lake project that contains a directory."""
    for root in [folder, *folder.parents]:
        if not any((root/name).exists() for name in ("lakefile.toml", "lakefile.lean")):
            continue
        if (root/f"{NAME}.lean").exists():
            return compiled("this repository", root)
        try:
            manifest = json.loads((root/"lake-manifest.json").read_text())
        except (OSError, ValueError):
            return None
        for package in manifest.get("packages", []):
            if package.get("name", "").strip("«»") == "verilog2lean":
                place = (root/package["dir"] if package.get("type") == "path" else
                         root/manifest.get("packagesDir", ".lake/packages")/"verilog2lean")
                return compiled("the Lake project around this directory", place, root)
        return None
    return None


def find():
    """The library to use, or None if there is no compiled one."""
    named = os.environ.get("VERILOG2LEAN_LIBRARY")
    if named:
        return compiled("VERILOG2LEAN_LIBRARY", Path(named).expanduser().absolute())
    return (around(Path.cwd()) or compiled("the checkout of this package", sources())
            or compiled("the user's cache", cache()))


def environment():
    """The environment in which Lean finds the library and its own version."""
    library = find()
    if library is None:
        named = os.environ.get("VERILOG2LEAN_LIBRARY")
        raise Unsupported(f"no compiled library below VERILOG2LEAN_LIBRARY={named}" if named else
                          "the Lean library is not compiled. Run `lake build Verilog2Lean` in a Lake project "
                          "that contains it, or `verilog2lean setup` elsewhere")
    if library.same_sources() is False:
        print(f"Warning: the Lean library in {library.root} belongs to another version of verilog2lean. "
              "Install the Python package and the library from the same release.", file=sys.stderr)
    env = dict(os.environ, LEAN_PATH=str(library.path))
    if library.toolchain:
        env.setdefault("ELAN_TOOLCHAIN", library.toolchain)
    return env


def toolchain_environment():
    """The environment for programs that come with Lean and need no library."""
    library = find()
    pinned = library.toolchain if library else pin(sources())
    env = dict(os.environ)
    if pinned:
        env.setdefault("ELAN_TOOLCHAIN", pinned)
    return env


def setup():
    """Compile the library into the user's cache, unless it is there. Returns its directory."""
    target, root = cache(), sources()
    if compiled("", target):
        return target
    lake = shutil.which("lake")
    if not lake:
        raise Unsupported("lake was not found. Install elan, the installer of Lean, first")
    target.parent.mkdir(parents=True, exist_ok=True)
    # Build beside the target and move it at the end, so that nobody sees half a library.
    work = Path(tempfile.mkdtemp(prefix="build-", dir=target.parent))
    try:
        for name in ["lakefile.toml", "lake-manifest.json", "lean-toolchain", *files(root)]:
            (work/name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root/name, work/name)
        env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
        env["ELAN_TOOLCHAIN"] = pin(root)     # The cache is named after this version, whatever the shell asks for.
        subprocess.run([lake, "build", NAME], cwd=work, env=env, check=True)
        try:
            work.rename(target)
        except OSError:
            if not compiled("", target):        # Another setup may have finished first.
                raise
    finally:
        shutil.rmtree(work, ignore_errors=True)
    return target


def main():
    try:
        print(f"The Lean library is ready in {setup()}")
    except (Unsupported, OSError, subprocess.SubprocessError) as e:
        sys.exit(f"Setup failed: {e}")


if __name__ == "__main__":
    main()
