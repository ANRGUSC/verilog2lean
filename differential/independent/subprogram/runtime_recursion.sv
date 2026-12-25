module runtime_recursion (
  input  logic [7:0] a,
  output logic [3:0] ones,
  output logic [7:0] rev
);
  function automatic logic [3:0] cnt(input logic [7:0] v, input integer n);
    if (n == 0) return 4'd0;
    return v[0] + cnt(v >> 1, n - 1);
  endfunction
  function automatic logic [7:0] flip(input logic [7:0] v, input integer n);
    if (n == 1) return v;
    return (flip(v & ((1 << n/2) - 1), n/2) << (n/2)) | flip(v >> (n/2), n/2);
  endfunction
  assign ones = cnt(a, 8);
  assign rev  = flip(a, 8);
endmodule
