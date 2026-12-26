module nc_alu (input logic [3:0] a, b, input logic sub, output logic [3:0] y, output logic z, output logic c);
  assign {c, y} = sub ? {1'b0, a} - b : a + b;
  assign z = y == 0;
endmodule
module name_connections (
  input  logic [3:0] a, b,
  input  logic sub,
  output logic [3:0] y, y2, y3,
  output logic z, z2, c
);
  nc_alu u0 (.*);
  nc_alu u1 (.a, .b(y), .sub(1'b1), .y(y2), .z(z2), .c());
  nc_alu u2 (.*, .a(b), .b(a), .y(y3), .z(), .c());
endmodule
