module updown_counter (
  input  logic clk, rst, en, up,
  output logic [2:0] sat,
  output logic [3:0] bcd,
  output logic tc
);
  always_ff @(posedge clk)
    if (rst) begin sat <= 3'd4; bcd <= '0; end
    else if (en) begin
      if (up && !(&sat)) sat <= sat + 1'b1;
      else if (!up && |sat) sat <= sat - 1'b1;
      if (up) bcd <= tc ? 4'd0 : bcd + 4'd1;
      else    bcd <= tc ? 4'd9 : bcd - 4'd1;
    end
  assign tc = up ? bcd == 4'd9 : bcd == 4'd0;
endmodule
