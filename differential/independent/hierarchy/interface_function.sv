interface ia_pair;
  logic [3:0] hi, lo;
  function automatic logic [3:0] mix(input logic [3:0] k);
    return (hi & k) | (lo & ~k);
  endfunction
endinterface
module ia_cross (ia_pair p, ia_pair q, input logic x);
  assign q.hi = x ? p.lo : p.hi;
  assign q.lo = x ? p.hi : p.lo;
endmodule
module interface_function (
  input  logic [3:0] a, b, k,
  input  logic x,
  output logic [3:0] hi, lo, m
);
  ia_pair i0 ();
  ia_pair i1 ();
  assign i0.hi = a;
  assign i0.lo = b;
  ia_cross c (.p(i0), .q(i1), .x(x));
  assign hi = i1.hi;
  assign lo = i1.lo;
  always_comb m = i1.mix(k);
endmodule
