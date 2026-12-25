module shift_arith (
  input  logic signed [7:0] s,
  input  logic [7:0] u,
  input  logic [2:0] n,
  output logic [7:0] s_asr, u_asr, cast_asr, tainted, self_asr,
  output logic [15:0] wide_asr, wide_shl
);
  assign s_asr    = s >>> n;
  assign u_asr    = u >>> n;
  assign cast_asr = $signed(u) >>> n;
  assign tainted  = (s >>> n) | 8'h00;
  assign self_asr = {s >>> n} | 8'h00;
  assign wide_asr = s >>> n;
  assign wide_shl = s <<< n;
endmodule
