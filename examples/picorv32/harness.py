"""Build the reset ROM and result latch from the pinned executable."""
import sys
import hashlib
from pathlib import Path
import struct


def read_elf(path):
    data = path.read_bytes()
    header = struct.unpack_from("<16sHHIIIIIHHHHHH", data)
    if (header[0][:6], header[1], header[2]) != (b"\x7fELF\x01\x01", 2, 243):
        raise ValueError(f"Expected linked RV32 little endian at {path}")
    entry, offset, stride, count = header[4], header[5], header[9], header[10]
    segments = [struct.unpack_from("<8I", data, offset+i*stride) for i in range(count)]
    (rx,) = [s for s in segments if s[0] == 1 and s[6] == 5]
    _, start, base, physical, size, length, _, _ = rx
    if (physical != base or size != length or start+size > len(data) or
            not base <= entry < base+size or size > 236 or entry % 2):
        raise ValueError(f"Unsupported load layout at {path}")
    return base, entry, data[start:start+size]




ELF = "7b39d42f651e226d9014adfee965504d0074c709bf1d4a5120465275f31ebd82"
RTL = "0836050971b3c6cdd28ac3b1e5719a67fb645161912bef1e472e63995ceb0622"



def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unrecognized artifact: {path}")
    return data


def harness(elf):
    pinned(elf, ELF)
    base, entry, code = read_elf(elf)
    if entry != base or base % 4 or len(code) != 12:
        raise ValueError("Expected an aligned three-instruction function")
    # Fall through from five boot instructions into the exact ELF bytes.
    # ADDI sign-extends its immediate, so round the LUI half up at bit 11.
    words = [
        "32'h00000093",  # addi ra,zero,0
        "{xhi[31:12],12'h537}",  # lui a0,hi(x)
        "{x[11:0],20'h50513}",   # addi a0,a0,lo(x)
        "{yhi[31:12],12'h5b7}",
        "{y[11:0],20'h58593}",
    ]
    boot = base - 4 * len(words)
    words.extend(f"32'h{v:08x}" for v, in struct.iter_unpack("<I", code))
    rom = "\n".join(f"      32'h{boot+4*i:08x}: rdata = {w};"
                    for i, w in enumerate(words))
    return f"""module symbolic(input clk, input [31:0] arg_x, arg_y, output ok, output reg [31:0] result = 0);
  reg resetn = 0;
  reg [31:0] x, y;
  wire [31:0] xhi = x + 32'h800, yhi = y + 32'h800;
  reg entered = 0, returned = 0, done = 0, bad = 0;
  wire valid, instr, trap;
  wire retire, fault, halt, intr;
  wire [63:0] ord;
  wire [31:0] pc, npc, op, rs1, rs2, wd;
  wire [4:0] rd, a, b;
  wire [3:0] rm, wm;
  reg [3:0] count=0;
  reg complete=0;
  wire skip_move = y < x;
  wire [31:0] start_pc = 32'h{entry:08x};
  wire [3:0] strb;
  wire [31:0] addr, wdata;
  reg [31:0] rdata;
  wire ready = resetn && !done;
  always @* begin
    case (addr)
{rom}
      32'h00000000: rdata = 32'h00a02023; // sw a0,0(zero)
      default: rdata = 32'h00000013; // prefetch padding
    endcase
  end
  picorv32 #(.REGS_INIT_ZERO(1), .PROGADDR_RESET(32'h{boot:08x})) cpu (
    .rvfi_valid(retire), .rvfi_order(ord), .rvfi_trap(fault), .rvfi_intr(intr),
    .rvfi_halt(halt), .rvfi_pc_rdata(pc), .rvfi_pc_wdata(npc), .rvfi_insn(op),
    .rvfi_rs1_addr(a), .rvfi_rs2_addr(b), .rvfi_rs1_rdata(rs1), .rvfi_rs2_rdata(rs2),
    .rvfi_rd_addr(rd), .rvfi_rd_wdata(wd), .rvfi_mem_rmask(rm), .rvfi_mem_wmask(wm),
    .clk(clk), .resetn(resetn), .trap(trap),
    .mem_valid(valid), .mem_ready(ready), .mem_instr(instr),
    .mem_addr(addr), .mem_wdata(wdata), .mem_wstrb(strb), .mem_rdata(rdata),
    .pcpi_wr(1'b0), .pcpi_rd(32'b0), .pcpi_wait(1'b0),
    .pcpi_ready(1'b0), .irq(32'b0)
  );
  always @(posedge clk) begin
    resetn <= 1;
    if (!resetn) begin
      x <= arg_x;
      y <= arg_y;
    end else if (!done) begin
      if (retire && !complete) begin
        count <= count+1;
        if (fault || halt || intr || ord != count || rm != 0 || wm != 0) bad <= 1;
        if (count < 5) begin
          if (pc != 32'h{boot:08x}+4*count || npc != pc+4) bad <= 1;
          case (count)
            0: if (rd != 1 || wd != 0) bad <= 1;
            1: if (rd != 10 || wd != (xhi & 32'hfffff000)) bad <= 1;
            2: if (rd != 10 || wd != x) bad <= 1;
            3: if (rd != 11 || wd != (yhi & 32'hfffff000)) bad <= 1;
            4: if (rd != 11 || wd != y) bad <= 1;
          endcase
        end else if (count == 5) begin
          if (pc != start_pc || op != 32'h00a5e463 || a != 11 || b != 10 ||
              rs1 != y || rs2 != x || rd != 0 ||
              npc != start_pc + (skip_move ? 8 : 4)) bad <= 1;
        end else if (count == 6 && !skip_move) begin
          if (pc != start_pc+4 || op != 32'h00058513 || a != 11 || rs1 != y ||
              rd != 10 || wd != y || npc != start_pc+8) bad <= 1;
        end else begin
          if (pc != start_pc+8 || op != 32'h00008067 || a != 1 ||
              rs1 != 0 || rd != 0 || npc != 0) bad <= 1;
          complete <= 1;
        end
      end
      if (trap) bad <= 1;
      if (valid && ready) begin
        if (|strb) begin
          done <= 1;
          result <= wdata;
          if (!returned || instr || addr != 0 || strb != 4'hf ||
              wdata != (x < y ? y : x)) bad <= 1;
        end else if (!instr) bad <= 1;
        else if (addr == 32'h{entry:08x}) entered <= 1;
        else if (addr == 0 && entered) returned <= 1;
      end
    end
  end
  assign ok = done && complete && !bad;
endmodule
"""


if __name__ == "__main__":
    elf, rtl = map(Path, sys.argv[1:])
    Path("symbolic_pico.v").write_bytes(pinned(rtl, RTL))
    Path("top.v").write_text(harness(elf))
