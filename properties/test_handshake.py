"""Run from the project root with python3 -m unittest properties.test_handshake."""
import json
from pathlib import Path
import unittest

from verilog2lean.frontend import elaborate
from verilog2lean.lower import Circuit
from .check import Interface, emit
from .sat_compare import monitor, sat


class Handshake(unittest.TestCase):
    def test_capture(self):
        files = ["properties/handshake.sv"]
        source = Path("properties/handshake.sva").read_text()
        vector = json.loads(Path("properties/transfer.json").read_text())
        for bug in (0, 1):
            with self.subTest(bug=bug):
                params = {"BUG": bug}
                module, _ = elaborate(files, "handshake", params, [])
                io = Interface(Circuit(module).build())
                props = io.parse(source)
                observer = monitor("handshake", io, params, props)
                self.assertEqual(sat(files, observer, len(props), 60),
                                 [dict(rule=1, holds=not bug, enabled=True)])
                _, expected = emit(io, props, vector if bug else None)
                self.assertIn("notAlways_1" if bug else "canEnable_1", expected)
