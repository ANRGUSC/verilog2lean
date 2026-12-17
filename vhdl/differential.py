"""Compare VHDL simulation and synthesized Verilog on three canonical designs."""
import json
import os
from pathlib import Path
import resource
import subprocess
from tempfile import TemporaryDirectory
import time

from verilog2lean.frontend import digest
from .__main__ import synthesize

VHDL = """library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.textio.all;
entity oracle is end;
architecture sim of oracle is
  signal a, b, y, q : unsigned(7 downto 0);
  signal lhs, rhs, z : unsigned(15 downto 0);
  signal clk, rst, en : std_logic := '0';
begin
  comb : entity work.combine port map (a, b, y);
  pipe : entity work.pipeadder port map (clk, lhs, rhs, z);
  acc : entity work.accumulator port map (clk, rst, en, a, b, q);
  process
    variable row : line;
  begin
    for i in 0 to 65535 loop
      a <= to_unsigned(i / 256, 8);
      b <= to_unsigned(i mod 256, 8);
      lhs <= to_unsigned(i, 16);
      rhs <= to_unsigned((101*i + 65535) mod 65536, 16);
      if i mod 251 = 0 then rst <= '1'; else rst <= '0'; end if;
      if i mod 3 = 0 then en <= '0'; else en <= '1'; end if;
      wait for 1 ns;
      clk <= '1';
      wait for 1 ns;
      write(row, to_hstring(y) & " " & to_hstring(z) & " " & to_hstring(q));
      writeline(output, row);
      clk <= '0';
    end loop;
    wait;
  end process;
end;
"""
VERILOG = """module oracle;
  reg clk = 0;
  reg [7:0] a, b;
  reg [15:0] lhs, rhs;
  reg rst, en;
  wire [7:0] y, q;
  wire [15:0] z;
  combine comb(.a(a), .b(b), .y(y));
  pipeadder pipe(.clk(clk), .a(lhs), .b(rhs), .y(z));
  accumulator acc(.clk(clk), .rst(rst), .en(en), .a(a), .b(b), .y(q));
  integer i;
  initial begin
    for (i = 0; i < 65536; i = i+1) begin
      a = i >> 8;
      b = i;
      lhs = i;
      rhs = 101*i + 65535;
      rst = (i % 251 == 0);
      en = (i % 3 != 0);
      #1 clk = 1;
      #1 $display("%02h %04h %02h", y, z, q);
      clk = 0;
    end
  end
endmodule
"""


def compare(reference, synthesized):
    vhdl, verilog = reference.lower().splitlines(), synthesized.lower().splitlines()
    if len(vhdl) != 65536 or len(verilog) != 65536:
        raise ValueError(f"incomplete simulations, {len(vhdl)} and {len(verilog)} rows")
    for i, (x, y) in enumerate(zip(vhdl, verilog)):
        a, b = divmod(i, 256)
        # The initial state is unspecified. Sample zero applies reset first.
        if i % 251 == 0:
            q = 0
        elif i % 3 != 0:
            q = (q + (a ^ b)) & 255
        expected = f"{((a + b) ^ (a - b)) & 255:02x} {(102*i + 65535) & 65535:04x} {q:02x}"
        if expected != x or x != y:
            raise ValueError(f"row {i}, expected {expected}, VHDL {x}, Verilog {y}")
    return digest("\n".join(vhdl).encode())


def run(root):
    def invoke(*args):
        p = subprocess.run(args, cwd=root, timeout=60, text=True, capture_output=True)
        if p.returncode or p.stderr:
            raise RuntimeError(f"{args} gave exit {p.returncode}, {p.stderr[-1000:]}")
        return p.stdout

    start = time.monotonic()
    ghdl = os.environ.get("GHDL", "ghdl")
    if os.path.dirname(ghdl):
        ghdl = str(Path(ghdl).absolute())
    result = {}
    for name in ["combine", "pipeadder", "accumulator"]:
        source = Path("vhdl/examples", name + ".vhd").read_bytes()
        (root / (name + ".vhd")).write_bytes(source)
        converted, details = synthesize([source], name, {}, 60)
        (root / (name + ".v")).write_bytes(converted)
        result[name] = dict(source_sha256=digest(source), verilog_sha256=details["verilog_sha256"])
    (root / "oracle.vhd").write_text(VHDL)
    (root / "oracle.v").write_text(VERILOG)
    invoke(ghdl, "-a", "--std=08", "combine.vhd", "pipeadder.vhd", "accumulator.vhd", "oracle.vhd")
    source_rows = invoke(ghdl, "-r", "--std=08", "oracle")
    invoke("iverilog", "-g2012", "-s", "oracle", "-o", "sim", "combine.v", "pipeadder.v", "accumulator.v", "oracle.v")
    synthesized_rows = invoke("vvp", "sim")
    result.update(kind="finite differential simulation", rows=65536,
                  normalized_sha256=compare(source_rows, synthesized_rows),
                  seconds=time.monotonic()-start, tokens=None,
                  peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        run(Path(directory))
