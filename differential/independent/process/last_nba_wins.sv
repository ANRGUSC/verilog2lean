module last_nba_wins (
  input  logic clk, rst, x, y,
  input  logic [7:0] d,
  output logic [7:0] q
);
  always_ff @(posedge clk) begin
    q <= q + 8'd1;
    if (x) q[3:0] <= d[3:0];
    if (y) q[5:2] <= d[7:4];
    if (x & y) q[7] <= ~q[7];
    if (rst) q <= 8'h0F;
  end
endmodule
