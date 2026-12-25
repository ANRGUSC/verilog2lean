module function_loop_accum (
  input  logic [7:0] a, b,
  output logic [3:0] ones,
  output logic [7:0] rev, gray2bin,
  output logic [3:0] hamm
);
  function automatic [3:0] popcount(input [7:0] v);
    integer k;
    begin
      popcount = 0;
      for (k = 0; k < 8; k = k + 1) popcount = popcount + v[k];
    end
  endfunction
  function automatic [7:0] reverse(input [7:0] v);
    integer k;
    for (k = 0; k < 8; k = k + 1) reverse[k] = v[7-k];
  endfunction
  function automatic [7:0] g2b(input [7:0] g);
    integer k;
    begin
      g2b[7] = g[7];
      for (k = 6; k >= 0; k = k - 1) g2b[k] = g2b[k+1] ^ g[k];
    end
  endfunction
  assign ones     = popcount(a);
  assign rev      = reverse(a);
  assign gray2bin = g2b(a);
  assign hamm     = popcount(reverse(a) ^ reverse(b));
endmodule
