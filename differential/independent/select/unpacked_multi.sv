module unpacked_multi (
  input  logic clk, rst, we,
  input  logic [1:0] r, c,
  input  logic [5:0] d,
  output logic [5:0] q,
  output logic [5:0] corner
);
  logic [5:0] m [0:3][3:0];
  integer i, j;
  always_ff @(posedge clk)
    if (rst) begin
      for (i = 0; i < 4; i = i + 1)
        for (j = 0; j < 4; j = j + 1)
          m[i][j] <= i * 8 + j;
    end else if (we)
      m[r][c] <= d;
  assign q = m[r][c];
  assign corner = m[3][0];
endmodule
