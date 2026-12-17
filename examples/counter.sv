// The load at the terminal count has priority over increment.
module counter #(parameter W = 8, parameter LIMIT = 11)
    (input logic clk, rst, en, output logic [W-1:0] count);
  always_ff @(posedge clk)
    if (rst) count <= 0;
    else if (en) count <= count == LIMIT ? 0 : count + 1'b1;
endmodule
