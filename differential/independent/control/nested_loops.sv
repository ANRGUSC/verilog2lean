module nested_loops (
  input  logic [15:0] m,
  output logic [15:0] tr,
  output logic [3:0] tri_par,
  output logic [3:0] colsum
);
  logic [3:0][3:0] p;
  assign p = m;
  always_comb begin
    for (int r = 0; r < 4; r++)
      for (int c = 0; c < 4; c++)
        tr[r*4 + c] = m[c*4 + r];
    tri_par = '0;
    for (int r = 0; r < 4; r++)
      for (int c = 0; c <= r; c++)
        tri_par[r] = tri_par[r] ^ p[r][c];
    colsum = '0;
    foreach (p[r]) colsum = colsum ^ p[r];
  end
endmodule
