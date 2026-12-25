module array_queries (
  input  logic [2:9] a,
  input  logic [10:3] b,
  output logic [7:0] rev,
  output logic [7:0] info,
  output logic [7:0] sum
);
  integer k;
  always_comb begin
    rev = '0;
    for (k = $low(a); k <= $high(a); k = k + 1)
      rev[k - $low(a)] = a[k];
  end
  assign info = $left(a) + $right(a) * 2 + $left(b) + $size(b) + $bits({a, b});
  assign sum  = {7'd0, a[$left(a)]} + {7'd0, b[$left(b)]} + {7'd0, b[$right(b)]};
endmodule
