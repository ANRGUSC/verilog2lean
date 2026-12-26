module const_recursion (
  input  logic [7:0] a,
  output logic [7:0] w, f, g, scaled,
  output logic [15:0] tbl
);
  function automatic integer log2up(input integer n);
    if (n <= 1) log2up = 0;
    else log2up = 1 + log2up((n + 1) / 2);
  endfunction
  function automatic integer fib(input integer n);
    if (n < 2) return n;
    return fib(n - 1) + fib(n - 2);
  endfunction
  function automatic integer gcd(input integer x, input integer y);
    return (y == 0) ? x : gcd(y, x % y);
  endfunction
  localparam integer W = log2up(100);
  localparam integer F = fib(11);
  localparam integer G = gcd(252, 105);
  localparam [15:0] T = {4'(fib(6)), 4'(log2up(9)), 4'(log2up(8)), 4'(log2up(1))};
  wire [W-1:0] low = a;
  assign w = W;
  assign f = F;
  assign g = G;
  assign scaled = low * G;
  assign tbl = T;
endmodule
