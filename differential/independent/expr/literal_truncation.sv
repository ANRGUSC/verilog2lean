module literal_truncation (
  input  logic [7:0] a,
  output logic [7:0] y_hex, y_dec, y_bin, y_pad
);
  assign y_hex = a ^ 8'hABC;
  assign y_dec = a + 4'd21;
  assign y_bin = a | 3'b11_010;
  assign y_pad = a ^ 8'hF;
endmodule
