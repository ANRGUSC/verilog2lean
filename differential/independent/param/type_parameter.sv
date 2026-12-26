module tp_ext #(parameter type T = logic [3:0], parameter int W = $bits(T)) (
  input  logic [7:0] raw,
  output logic [15:0] ext,
  output logic [7:0] w,
  output logic neg
);
  T v;
  assign v = T'(raw[W-1:0]);
  assign ext = v;
  assign neg = v < 0;
  assign w = W;
endmodule
module type_parameter (
  input  logic [7:0] raw,
  output logic [15:0] e0, e1, e2,
  output logic [7:0] w0, w1, w2,
  output logic n0, n1, n2
);
  tp_ext u0 (.raw, .ext(e0), .w(w0), .neg(n0));
  tp_ext #(.T(logic signed [4:0])) u1 (.raw, .ext(e1), .w(w1), .neg(n1));
  tp_ext #(.T(byte)) u2 (.raw, .ext(e2), .w(w2), .neg(n2));
endmodule
