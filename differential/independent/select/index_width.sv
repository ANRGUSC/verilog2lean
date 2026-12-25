module index_width (
  input  logic [7:0] d,
  input  logic [2:0] i, j,
  output logic wrap_add, wrap_sub,
  output logic guarded,
  output logic [1:0] pair
);
  assign wrap_add = d[i + j];
  assign wrap_sub = d[i - 3'd1];
  assign guarded  = (i + 1 < 8) ? d[i + 1] : 1'b0;
  assign pair     = d[{i[2:1], 1'b0} +: 2];
endmodule
