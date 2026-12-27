// A sink records the most recent accepted bit. BUG=1 samples stale data.
module handshake #(parameter BUG = 0)
  (input clk, rst, valid, ready, data, output reg captured);
  reg previous;
  always @(posedge clk) begin
    if (rst) begin
      previous <= 0;
      captured <= 0;
    end else begin
      previous <= data;
      if (valid && ready)
        captured <= BUG ? previous : data;
    end
  end
endmodule
