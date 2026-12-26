module ov_leaf #(parameter W = 4, parameter K = 3, parameter D = K + 1) (
  input  wire [W-1:0] a, output wire [15:0] y
);
  localparam S = W * 100;
  assign y = a * K + D + S;
endmodule
module overrides (
  input  wire [7:0] a,
  output wire [15:0] y_def, y_pos, y_name, y_dp, y_dep
);
  ov_leaf               u0 (.a(a[3:0]), .y(y_def));
  ov_leaf #(8, 5)       u1 (.a(a), .y(y_pos));
  ov_leaf #(.D(0), .W(2)) u2 (.a(a[1:0]), .y(y_name));
  ov_leaf               u3 (.a(a[5:0]), .y(y_dp));
  defparam u3.W = 6;
  defparam u3.K = 10;
  ov_leaf #(.K(7), .D()) u4 (.a(a[3:0]), .y(y_dep));
endmodule
