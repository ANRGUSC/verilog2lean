module comb_function_read (
  input  logic [3:0] a, b, m,
  output logic [3:0] y
);
  function automatic logic [3:0] blend(input logic [3:0] x);
    blend = (x & m) | (b & ~m);
  endfunction
  always_comb y = blend(a);
endmodule
