"""Choose the Yosys that reads Verilog, refuse one that is too old, and name files so that it finds them."""
import functools
import os
import re
import shutil
import subprocess

from .expr import Unsupported

OLDEST = (0, 52)


@functools.lru_cache(maxsize=None)
def yosys_version(tool):
    """For example (0, 52), or None if the tool does not say."""
    try:
        out = subprocess.run([tool, "-V"], capture_output=True, text=True, timeout=300).stdout
    except (OSError, subprocess.SubprocessError):
        return None
    m = re.match(r"Yosys (\d+)\.(\d+)", out)
    return (int(m[1]), int(m[2])) if m else None


def yosys():
    """YOSYS if set, then an installed yosys, then YoWASP Yosys. A version that is known to be old is refused."""
    named = os.environ.get("YOSYS")
    tried = [named] if named else [x for x in ("yosys", "yowasp-yosys") if shutil.which(x)]
    old = None
    for tool in tried:
        found = yosys_version(tool)
        if found is None or found >= OLDEST:
            return tool
        old = old or f"{tool} is version {found[0]}.{found[1]}"
    if old:
        raise Unsupported(f"{old}, and only {OLDEST[0]}.{OLDEST[1]} or later is tested. "
                          "Install yowasp-yosys with pip, or name a newer Yosys in the variable YOSYS")
    return "yosys"


def paths(tool, text, back=False):
    """YoWASP Yosys sees a private, empty directory in place of /tmp. It reaches the real one
    by a relative path. The two extra characters tell such a path from one that the user wrote."""
    if not os.path.basename(tool).startswith("yowasp"):
        return text
    around = os.path.relpath("/tmp") + "/./"
    return text.replace(around, "/tmp/") if back else re.sub(r"(?<![\w./-])(-I)?/tmp/", lambda m: (m[1] or "") + around, text)
