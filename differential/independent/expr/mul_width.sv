module mul_width (
  input  logic [7:0] u,
  input  logic signed [7:0] s, t,
  output logic [15:0] uu, narrow, ss, su_bad, su_good,
  output logic [7:0] hi
);
  assign uu      = u * u;
  assign narrow  = {u * u};
  assign ss      = s * t;
  assign su_bad  = s * u;
  assign su_good = s * $signed({1'b0, u});
  assign hi      = (s * t) >>> 8;
endmodule
