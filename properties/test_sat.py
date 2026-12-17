"""Positive and rejection controls for independent frame alignment."""
from unittest import TestCase

from .sat_compare import monitor, sat
from .test_check import interface


class Placement(TestCase):
    def test_sensitivity(self):
        files = ["properties/bank.sv"]
        io = interface(files[0], "bank")
        goals = io.parse("""
            assert property (@(posedge clk) rst_n && load |=> q == $past(d));
            assert property (@(posedge clk) rst_n && load |=> q == d);
            assert property (@(posedge clk) rst_n && load |-> q == d);
            assert property (@(posedge clk) !rst_n |=> q == 8'h0);
            assert property (@(posedge clk) !rst_n |-> q == 8'h0);
            assert property (@(posedge clk) !rst_n |-> !accepted);
            assert property (@(posedge clk) !rst_n |=> !accepted);
            assert property (@(posedge clk) rst_n |-> accepted == load);
            assert property (@(posedge clk) q == 8'd42 && !load && rst_n |=> $stable(q));
        """)
        observer = monitor("bank", io, {}, goals)
        answers = sat(files, observer, len(goals), 60)
        self.assertEqual([r["holds"] for r in answers],
                         [True, False, False, True, False, True, False, True, True])
        self.assertTrue(all(r["enabled"] for r in answers))
