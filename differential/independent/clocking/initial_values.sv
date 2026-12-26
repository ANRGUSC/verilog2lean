module initial_values (
  input  logic clk, en,
  output logic [3:0] a, b,
  output logic [7:0] ring,
  output logic never
);
  logic [3:0] a_r = 4'd12;
  logic nv = 1'b1;
  reg [3:0] b_r;
  integer i;
  initial begin
    b_r = 4'd3;
    b_r = b_r << 1;
    for (i = 0; i < 8; i = i + 1) ring[i] = (i % 3 == 0);
  end
  always @(posedge clk) begin
    if (en) a_r <= a_r + 4'd1;
    b_r <= b_r - {3'd0, en};
    ring <= {ring[6:0], ring[7]};
    if (a_r == 4'd12 && !en && b_r == 4'd0) nv <= 1'b0;
  end
  assign a = a_r;
  assign b = b_r;
  assign never = nv;
endmodule
