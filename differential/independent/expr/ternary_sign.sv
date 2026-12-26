module ternary_sign (
  input  logic sel,
  input  logic signed [3:0] s4,
  input  logic signed [5:0] s6,
  input  logic [5:0] u6,
  output logic [11:0] y_mixed, y_signed, y_cat,
  output logic [6:0] y_add
);
  assign y_mixed  = sel ? s4 : u6;
  assign y_signed = sel ? s4 : s6;
  assign y_cat    = {sel ? s4 : s6};
  assign y_add    = (sel ? s4 : s6) + 7'sd1;
endmodule
