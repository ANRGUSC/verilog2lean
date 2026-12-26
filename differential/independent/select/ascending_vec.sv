module ascending_vec (
  input  logic [0:7] a,
  input  logic [2:0] i,
  output logic [0:7] inc, setb,
  output logic msb, lsb, picked,
  output logic [2:0] sl,
  output logic [7:0] copy
);
  assign inc    = a + 8'd1;
  assign msb    = a[0];
  assign lsb    = a[7];
  assign picked = a[i];
  assign sl     = a[1:3];
  assign copy   = a;
  always_comb begin
    setb = '0;
    setb[i] = 1'b1;
  end
endmodule
