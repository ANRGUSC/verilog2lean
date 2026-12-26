module tristate_bus (
  input  wire [1:0] sel,
  input  wire [3:0] a, b, c,
  output wire [3:0] y
);
  tri [3:0] bus;
  assign bus = (sel == 2'd0) ? a : 4'bz;
  assign bus = (sel == 2'd1) ? b : 'z;
  bufif1 g [3:0] (bus, c, sel[1]);
  assign y = bus;
endmodule
