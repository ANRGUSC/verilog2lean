module latch_missing_case (
  input  logic rst,
  input  logic [1:0] op,
  input  logic [3:0] a, b,
  output logic [3:0] y,
  output logic v
);
  always @* begin
    v = 1'b1;
    if (rst) y = 4'd0;
    else case (op)
      2'd0: y = a;
      2'd1: y = b;
      2'd2: y = a + b;
      default: v = 1'b0;
    endcase
  end
endmodule
