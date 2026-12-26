module pwm_debounce (
  input  logic clk, rst, btn,
  input  logic [2:0] duty,
  output logic pwm, clean,
  output logic [2:0] cnt
);
  logic [2:0] cmp;
  logic [1:0] same;
  assign pwm = cnt < cmp;
  always_ff @(posedge clk) begin
    if (rst) begin cnt <= '0; cmp <= '0; same <= '0; clean <= 1'b0; end
    else begin
      cnt <= cnt + 1'b1;
      if (&cnt) cmp <= duty;
      if (btn == clean) same <= '0;
      else if (same == 2'd2) begin clean <= btn; same <= '0; end
      else same <= same + 1'b1;
    end
  end
endmodule
