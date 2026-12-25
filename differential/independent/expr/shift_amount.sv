module shift_amount (
  input  logic [7:0] a,
  input  logic signed [7:0] sa,
  input  logic [7:0] big,
  input  logic signed [3:0] neg,
  input  logic [1:0] n, m,
  output logic [7:0] shr_big, shl_big, asr_big, shr_neg,
  output logic [15:0] shl_sum, shl_sum_wide
);
  assign shr_big = a >> big;
  assign shl_big = a << big;
  assign asr_big = sa >>> big;
  assign shr_neg = a >> neg;
  assign shl_sum = a << (n + m);
  assign shl_sum_wide = a << (n + m + 3'd0);
endmodule
