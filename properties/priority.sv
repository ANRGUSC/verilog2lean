// Enable takes priority over a synchronous reset.
module priority_bank(input clk_n, clear, write_en, input [3:0] data,
                     output reg [3:0] q);
   always @(negedge clk_n)
      if (write_en)
         q <= clear ? 4'd3 : data;
endmodule
