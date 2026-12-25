module async_load (
  input  logic clk, ctl, dir, d,
  output logic q, qn
);
  // ctl starts an asynchronous action, dir picks which, so set and clr exclude each other
  wire set = ctl & dir;
  wire clr = ctl & ~dir;
  always_ff @(posedge clk or posedge set or posedge clr)
    if (clr) begin q <= 1'b0; qn <= 1'b1; end
    else if (set) begin q <= 1'b1; qn <= 1'b0; end
    else begin q <= d ^ q; qn <= ~(d ^ q); end
endmodule
