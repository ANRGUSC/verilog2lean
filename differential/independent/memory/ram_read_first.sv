module ram_read_first (
  input  logic clk, we, re,
  input  logic [2:0] wa, ra,
  input  logic [7:0] d,
  output logic [7:0] q
);
  logic [7:0] mem [0:7];
  integer i;
  initial begin
    for (i = 0; i < 8; i = i + 1) mem[i] = i * 17;
    q = 8'd0;
  end
  always @(posedge clk) begin
    if (we) mem[wa] <= d;
    if (re) q <= mem[ra];
  end
endmodule
