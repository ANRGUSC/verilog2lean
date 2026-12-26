module tristate_output (
  input  wire oe, sel,
  input  wire [3:0] d, e,
  output wire [3:0] pad,
  output wire [3:0] rd
);
  wire [3:0] bus;
  assign pad = oe ? d : 4'bzzzz;
  assign bus = (oe & sel) ? d : 'z;
  assign bus = (oe & ~sel) ? e : 'z;
  assign rd = bus & 4'b0111;
endmodule
