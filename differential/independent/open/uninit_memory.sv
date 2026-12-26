module uninit_memory (
  input  logic clk, we,
  input  logic [2:0] wa, ra,
  input  logic [3:0] d,
  output logic [3:0] q, qr
);
  logic [3:0] mem [0:7];
  always_ff @(posedge clk) begin
    if (we) mem[wa] <= d;
    qr <= mem[ra];
  end
  assign q = mem[ra];
endmodule
