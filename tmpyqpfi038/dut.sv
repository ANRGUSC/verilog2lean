module dut(input clk, input rst, input go, output reg [3:0] n);
          always @(posedge clk) if (rst) n <= 0; else if (go) n <= n + 1;
          always @(*) if (n == 5) assume (!go);
          always @(*) assert (n != 9);
        endmodule