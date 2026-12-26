module odd_depth (
  input  logic clk, rst, we,
  input  logic [2:0] a,
  input  logic [3:0] d,
  output logic [3:0] q,
  output logic [3:0] x0, x5
);
  logic [3:0] mem [0:5];
  always_ff @(posedge clk)
    if (rst) for (int i = 0; i < 6; i++) mem[i] <= 4'(i);
    else if (we) mem[a] <= d;
  assign q  = (a < 3'd6) ? mem[a] : 4'hF;
  assign x0 = mem[0];
  assign x5 = mem[5];
endmodule
