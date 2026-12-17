module domains(input a_clk, b_clk, rst, din, output reg x, y);
  always @(posedge a_clk or posedge rst)
    if (rst) x <= 0; else x <= din;
  always @(negedge b_clk or posedge rst)
    if (rst) y <= 0; else y <= x;
endmodule
