// A synchronous, active-low reset and one byte write enable.
module bank #(parameter integer W=8)
(input logic clk, rst_n, load, input logic [W-1:0] d,
 output logic [W-1:0] q, output logic accepted);
   always_ff @(posedge clk)
      if (!rst_n) q <= '0;
      else if (load) q <= d;
   assign accepted = load && rst_n;
endmodule
