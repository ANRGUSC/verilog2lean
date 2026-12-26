module enable_priority (
  input  logic clk, rst_n, clr, load, en, up,
  input  logic [3:0] d,
  output logic [3:0] q,
  output logic [3:0] last
);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) q <= '0;
    else begin
      if (en) q <= up ? q + 1'b1 : q - 1'b1;
      if (load) q <= d;
      if (clr) q <= '0;
    end
  // no reset: keeps its value while rst_n is low, because the clock is gated by it here
  always_ff @(posedge clk) if (rst_n && load) last <= d;
endmodule
