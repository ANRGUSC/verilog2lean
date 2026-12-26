module indexed_parts (
  input  logic [31:0] d,
  input  logic [1:0] k,
  output logic [7:0] d_up, d_dn, a_up, a_dn,
  output logic [7:0] a_first
);
  wire [0:31] asc = d;
  assign d_up    = d[k*8 +: 8];
  assign d_dn    = d[31 - k*8 -: 8];
  assign a_up    = asc[k*8 +: 8];
  assign a_dn    = asc[31 - k*8 -: 8];
  assign a_first = asc[0:7];
endmodule
