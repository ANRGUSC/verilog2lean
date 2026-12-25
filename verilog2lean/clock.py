"""Time for searches: what this process and its solvers have computed so far.

A deadline in this time gives the same result on a busy machine."""
import os


def clock():
    t = os.times()
    return t.user + t.system + t.children_user + t.children_system
