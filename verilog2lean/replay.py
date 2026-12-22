"""Rebuild a model from its sidecar and insist on an identical result."""
import json
from .expr import Unsupported
from .frontend import Options, digest, elaborate
from .lower import Circuit


def circuit(module, meta):
    # Choices were already admitted or refused when the model was written.
    return Circuit(module, True, events=meta.get("event_mode", False),
                   ports_only=meta.get("ports_only", False),
                   features=meta.get("features", ())).build()


def rebuild(model):
    meta = json.loads(model.with_suffix(".json").read_bytes())
    data = model.read_bytes()
    if digest(data) != meta["lean_sha256"]:
        raise Unsupported("model digest mismatch")
    module, fresh = elaborate([s["path"] for s in meta["sources"]], meta["top"],
                              meta["parameters"], meta["defines"], options=Options.load(meta))
    c = circuit(module, meta)
    same = ("sv2v", "sources", "dependencies", "netlist_sha256")
    if (any(fresh.get(k) != meta.get(k) for k in same) or c.emit().encode() != data
            or any(meta.get(k, []) != c.info[k] for k in ("inputs", "choices", "events"))):
        raise Unsupported("re-elaboration drift")
    return c, meta
