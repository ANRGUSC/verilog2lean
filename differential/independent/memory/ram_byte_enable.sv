module ram_byte_enable (
  input  logic clk, rst,
  input  logic [3:0] be,
  input  logic [1:0] a,
  input  logic [31:0] d,
  output logic [31:0] q,
  output logic [7:0] b2
);
  logic [31:0] mem [4];
  always_ff @(posedge clk)
    if (rst) begin
      for (int i = 0; i < 4; i++) mem[i] <= {4{8'(i)}};
    end else begin
      for (int i = 0; i < 4; i++)
        if (be[i]) mem[a][8*i +: 8] <= d[8*i +: 8];
    end
  assign q = mem[a];
  assign b2 = mem[a ^ 2'd1][23:16];
endmodule
