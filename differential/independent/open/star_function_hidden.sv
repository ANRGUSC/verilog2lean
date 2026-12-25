module star_function_hidden (
  input  wire [3:0] a, m,
  output reg [3:0] y
);
  function [3:0] masked;
    input [3:0] x;
    masked = x & m;
  endfunction
  always @* y = masked(a);
endmodule
