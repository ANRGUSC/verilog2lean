module barrel_lzc (
  input  logic [15:0] d,
  input  logic [3:0] n,
  output logic [15:0] rol, ror,
  output logic [4:0] lz
);
  logic [15:0] st [0:4];
  assign st[0] = d;
  for (genvar k = 0; k < 4; k++) begin : g
    localparam int S = 1 << k;
    assign st[k+1] = n[k] ? {st[k][15-S:0], st[k][15 -: S]} : st[k];
  end
  assign rol = st[4];
  assign ror = {d, d} >> n;
  always_comb begin
    lz = 5'd16;
    for (int i = 0; i < 16; i++) if (d[i]) lz = 5'(15 - i);
  end
endmodule
