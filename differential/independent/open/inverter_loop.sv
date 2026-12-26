module inverter_loop (
  input  wire en, d,
  output wire y, ok
);
  assign y = en ? ~y : d;
  assign ok = en ^ d;
endmodule
