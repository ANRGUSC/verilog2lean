module conditional_x_merge (
  input  logic [3:0] a, b,
  output logic [3:0] m, land, lor, lxor, sum,
  output logic eq
);
  wire u = 1'bx;
  assign m    = u ? a : b;
  assign land = {4{u}} & a;
  assign lor  = {4{u}} | a;
  assign lxor = {4{u}} ^ {4{u}};
  assign sum  = a + u;
  assign eq   = ({u, a} == {u, b});
endmodule
