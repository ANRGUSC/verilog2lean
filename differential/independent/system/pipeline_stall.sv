module pipeline_stall (
  input  logic clk, rst, iv, stall, flush,
  input  logic [7:0] a, b,
  output logic v1, v2, v3,
  output logic [8:0] o
);
  logic [7:0] a1, b1;
  logic [8:0] s2;
  always_ff @(posedge clk)
    if (rst | flush) v1 <= 1'b0;
    else if (!stall) v1 <= iv;
  always_ff @(posedge clk)
    if (rst) begin a1 <= 0; b1 <= 0; end
    else if (!stall) begin a1 <= a; b1 <= b; end
  // a stall holds stage 1 and sends a bubble on
  always_ff @(posedge clk)
    if (rst) begin v2 <= 0; s2 <= 0; end
    else begin
      v2 <= v1 & ~stall & ~flush;
      s2 <= a1 + b1;
    end
  always_ff @(posedge clk)
    if (rst) begin v3 <= 0; o <= 0; end
    else begin
      v3 <= v2;
      if (v2) o <= s2 ^ {9{s2[8]}};
    end
endmodule
