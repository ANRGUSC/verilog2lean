module blocking_order (
  input  logic clk, rst,
  input  logic [7:0] d,
  output logic [7:0] after_write, before_write, mixed
);
  logic [7:0] t, u;
  always @(posedge clk) begin
    if (rst) begin
      t = 8'd0; u = 8'd0;
      after_write <= 8'd0; before_write <= 8'd0; mixed <= 8'd0;
    end else begin
      t = d + 8'd1;
      after_write <= t;
      t = t + after_write;
      mixed <= t;
      before_write <= u;
      u = d ^ t;
    end
  end
endmodule
