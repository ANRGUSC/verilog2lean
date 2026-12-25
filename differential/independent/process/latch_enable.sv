module latch_enable (
  input  logic clk, en, clr,
  input  logic [3:0] d,
  output logic [3:0] lq, cq, fq
);
  always_latch if (en) lq = d;
  always @* begin
    if (clr) cq = 4'd0;
    else if (en) cq = ~d;
  end
  always_ff @(posedge clk) fq <= lq ^ cq;
endmodule
