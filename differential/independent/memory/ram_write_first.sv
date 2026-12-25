module ram_write_first (
  input  logic clk, rst, we,
  input  logic [1:0] a,
  input  logic [5:0] d,
  output logic [5:0] q_blk, q_adr
);
  reg [5:0] m1 [3:0];
  reg [5:0] m2 [3:0];
  reg [1:0] ar;
  integer i;
  always @(posedge clk)
    if (rst) begin
      for (i = 0; i < 4; i = i + 1) m1[i] = i;
      q_blk <= 0;
    end else begin
      if (we) m1[a] = d;
      q_blk <= m1[a];
    end
  always @(posedge clk)
    if (rst) begin
      for (i = 0; i < 4; i = i + 1) m2[i] <= i;
      ar <= 0;
    end else begin
      if (we) m2[a] <= d;
      ar <= a;
    end
  assign q_adr = m2[ar];
endmodule
