module offset_ranges (
  input  logic [11:4] a,
  input  logic signed [3:-4] q,
  input  logic signed [2:0] k,
  output logic lo, hi, sel_neg,
  output logic [3:0] ipart, fpart, up,
  output logic [12:5] shifted
);
  assign lo      = a[4];
  assign hi      = a[11];
  assign ipart   = q[3:0];
  assign fpart   = q[-1:-4];
  assign sel_neg = q[k];
  assign up      = a[4 + k[1:0] +: 4];
  assign shifted = a;
endmodule
