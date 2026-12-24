"""Choose the strictest settings that admit a design, and record each reason.

Refusals carry the name of the option that would admit the construct. This
driver starts from the strict settings and adds one named option at a time.
It never changes what an option means, so a user can replay the result with
the explicit flags."""
from dataclasses import replace
import os
import shutil
import subprocess
from .expr import Unsupported
from .frontend import Options, elaborate, executable
from .lower import Circuit, FEATURES

ELABORATION = {"zero_delay", "pragmas", "late_declarations", "implicit_nets", "undriven", "tristate",
               "edge_order", "full_sensitivity"}


def front_ends(options):
    if options.sv2v or options.slang:
        return [options]
    found = [options]
    if shutil.which(executable(True)):
        found += [replace(options, slang=True), replace(options, slang=True, single_unit=True)]
    if shutil.which(os.environ.get("SV2V", "sv2v")):
        found.append(replace(options, sv2v=True))
    return found


def automatic(files, top, params, defines, *, options=None, timeout=120):
    options = options or Options()
    failures = []
    for start in front_ends(options):
        name = "slang (single unit)" if start.single_unit else "slang" if start.slang else "sv2v" if start.sv2v else "yosys"
        try:
            c, meta = settle(files, top, params, defines, start, timeout)
        except (Unsupported, subprocess.TimeoutExpired) as e:
            failures.append(dict(front_end=name, reason=str(e)[-600:]))
            continue
        meta.update(front_end=name, front_end_failures=failures)
        return c, meta
    raise Unsupported("\n".join(f"[{f['front_end']}] {f['reason']}" for f in failures))


def settle(files, top, params, defines, options, timeout):
    notes, module = [], None
    nondet = events = ports_only = False
    features = set()
    for _ in range(20):
        try:
            if module is None:
                module, meta = elaborate(files, top, params, defines, timeout, options=options)
            c = Circuit(module, nondet, events=events, ports_only=ports_only, features=features).build()
            if c.info["clock_as_data"] and "levels" not in features:
                raise Unsupported("clock level used as data: " + ", ".join(c.info["clock_as_data"]),
                                  need="levels")
        except Unsupported as e:
            need, before = e.need, (options, nondet, events, ports_only, set(features))
            if need in ELABORATION:
                options, module = replace(options, **{need: True}), None
            if need == "undriven" or need == "nondet":
                nondet = True
            if need in FEATURES:
                features.add(need)
            if need == "ports_only":
                ports_only = True
            # Sampled levels subsume edge events.
            events = (events or need == "events") and "levels" not in features
            if (options, nondet, events, ports_only, features) == before:
                raise
            notes.append(dict(option=need, reason=str(e).splitlines()[0][:300]))
            continue
        meta["relaxations"] = notes
        return c, meta
    raise Unsupported("automatic settings did not settle")
