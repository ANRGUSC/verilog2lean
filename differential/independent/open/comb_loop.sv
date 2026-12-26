module comb_loop (
  input  wire s, r,
  output wire q, qn
);
  assign q  = ~(r | qn);
  assign qn = ~(s | q);
endmodule
