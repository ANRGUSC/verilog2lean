"""Show results as notices of a GitHub check, which its API returns without the stored logs."""
import os


def notices(title, lines, size=3800, most=9):
    """At most ten notices belong to one step. The last line counts what did not fit."""
    if not os.environ.get("GITHUB_ACTIONS"):
        return
    parts = [""]
    for line in lines:
        if len(parts[-1]) + len(line) + 1 > size:
            parts.append("")
        parts[-1] += line[:size-1] + "\n"
    for n, part in enumerate(parts[:most]):
        text = part.replace("%", "%25").replace("\r", "").replace("\n", "%0A")
        print(f"::notice title={title} {n+1} of {len(parts)}::{text}", flush=True)
