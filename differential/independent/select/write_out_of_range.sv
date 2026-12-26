module write_out_of_range (
  input  logic [9:0] base,
  input  logic [3:0] i,
  input  logic [3:0] v,
  output logic [9:0] onebit, part_up, part_dn
);
  always_comb begin
    onebit = base;
    onebit[i] = v[0];
    part_up = base;
    part_up[i +: 4] = v;
    part_dn = base;
    part_dn[i -: 4] = v;
  end
endmodule
