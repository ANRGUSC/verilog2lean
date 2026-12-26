module packed_multi (
  input  logic [3:0][7:0] p,
  input  logic [1:0] i,
  input  logic [2:0] j,
  output logic [7:0] elem, lastdim,
  output logic abit,
  output logic [15:0] mid,
  output logic [3:0] nib,
  output logic [31:0] swapped, wr
);
  logic [0:1][1:0][7:0] t;
  assign elem    = p[i];
  assign abit    = p[i][j];
  assign mid     = p[2:1];
  assign nib     = p[i][j[2:0] & 3'd4 +: 4];
  assign swapped = {p[0], p[1], p[2], p[3]};
  assign t       = p;
  assign lastdim = t[0][0];
  always_comb begin
    wr = p;
    wr[i*8 + 3] = ~p[i][3];
  end
endmodule
