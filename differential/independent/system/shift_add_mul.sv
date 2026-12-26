module shift_add_mul (
  input  logic clk, rst, start,
  input  logic [7:0] a, b,
  output logic busy, done,
  output logic [15:0] p
);
  logic [7:0] m, hi, lo;
  logic [2:0] k;
  logic [8:0] t;
  assign t = hi + (lo[0] ? m : 8'd0);
  assign p = {hi, lo};
  always_ff @(posedge clk or posedge rst)
    if (rst) begin
      busy <= 0; done <= 0; k <= 0; m <= 0; hi <= 0; lo <= 0;
    end else begin
      done <= 0;
      if (!busy) begin
        if (start) begin busy <= 1; k <= 3'd7; m <= a; hi <= 0; lo <= b; end
      end else begin
        {hi, lo} <= {t, lo[7:1]};
        k <= k - 1;
        if (k == 0) begin busy <= 0; done <= 1; end
      end
    end
endmodule
