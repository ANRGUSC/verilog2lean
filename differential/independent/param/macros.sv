`define MC_W 8
`define MC_SUM(x, y) x + y
`define MC_MAX(x, y) ((x) > (y) ? (x) : (y))
`define MC_FAST
`undef MC_SLOW
module macros (
  input  logic [7:0] a, b,
  output logic [15:0] prod,
  output logic [7:0] big, sel, late
);
  localparam K = `MC_W;
  assign prod = `MC_SUM(a, b) * 2;
  assign big  = `MC_MAX(a ^ 8'h0F, b);
`ifdef MC_SLOW
  assign sel = 8'd0;
`elsif MC_FAST
  `ifndef MC_W
  assign sel = 8'd1;
  `else
  assign sel = a - `MC_W'd3;
  `endif
`else
  assign sel = 8'd2;
`endif
`undef MC_W
`define MC_W 5
  assign late = K + `MC_W;
endmodule
