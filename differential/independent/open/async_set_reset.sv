module async_set_reset (
  input  logic clk, rst, set, d,
  output logic q
);
  always_ff @(posedge clk or posedge rst or posedge set)
    if (rst) q <= 1'b0;
    else if (set) q <= 1'b1;
    else q <= d;
endmodule
