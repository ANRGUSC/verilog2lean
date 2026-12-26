module arbiters (
  input  logic clk, rst, hold,
  input  logic [3:0] req,
  output logic [3:0] fix, rr
);
  logic [3:0] mask;
  wire [3:0] mreq = req & mask;
  assign fix = req & -req;
  assign rr  = |mreq ? mreq & (~mreq + 4'd1) : req & (~req + 4'd1);
  always_ff @(posedge clk)
    if (rst) mask <= '1;
    else if (|rr && !hold) mask <= ~((rr - 4'd1) | rr);
endmodule
