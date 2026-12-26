module two_clock_ram (
  input  logic wclk, rclk, we,
  input  logic [1:0] wa, ra,
  input  logic [3:0] d,
  output logic [3:0] q
);
  logic [3:0] mem [0:3];
  initial begin
    mem[0] = 4'd8; mem[1] = 4'd4; mem[2] = 4'd2; mem[3] = 4'd1;
    q = '0;
  end
  always @(posedge wclk) if (we) mem[wa] <= d;
  always @(posedge rclk) q <= mem[ra];
endmodule
