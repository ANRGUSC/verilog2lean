module fill_literals (
  input  logic [4:0] a,
  input  logic s,
  output logic [36:0] ones,
  output logic [4:0] m, z, inc,
  output logic all1, all0, plain1,
  output logic [9:0] sel
);
  assign ones   = '1;
  assign m      = a ^ '1;
  assign z      = a & '0;
  assign inc    = a + '1;
  assign all1   = a == '1;
  assign all0   = a == '0;
  assign plain1 = a == 1'b1;
  assign sel    = s ? '1 : a;
endmodule
