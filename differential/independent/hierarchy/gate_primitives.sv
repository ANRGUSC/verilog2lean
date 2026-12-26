module gate_primitives (
  input  wire a, b, c,
  output wire s, co, nd, xn, n1, n2, bf
);
  wire t1, t2, t3;
  xor  x1 (s, a, b, c);
  and  (t1, a, b), (t2, a, c), (t3, b, c);
  or   o1 (co, t1, t2, t3);
  nand (nd, a, b, c);
  xnor (xn, a, b, c);
  not  (n1, n2, a);
  buf  b1 (bf, c);
endmodule
