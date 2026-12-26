module select_is_unsigned (
  input  logic signed [7:0] s,
  output logic [11:0] whole, sliced, bitsel, concat1, resigned,
  output logic lt_whole, lt_slice
);
  assign whole    = s;
  assign sliced   = s[7:0];
  assign bitsel   = s[7];
  assign concat1  = {s};
  assign resigned = $signed(s[7:4]);
  assign lt_whole = s < 8'sd1;
  assign lt_slice = s[7:0] < 8'sd1;
endmodule
