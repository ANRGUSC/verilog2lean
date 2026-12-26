module negedge_clock (
  input  wire clk_n, rst,
  input  wire [2:0] d,
  output reg  [2:0] a, b
);
  always @(negedge clk_n or posedge rst)
    if (rst) begin
      a <= 3'd0;
      b <= 3'd7;
    end else begin
      a <= d;
      b <= a;
    end
endmodule
