module register_file (
  input  logic clk, rst_n, we,
  input  logic [2:0] rd, rs1, rs2,
  input  logic [7:0] wd,
  output logic [7:0] r1, r2,
  output logic fwd
);
  logic [7:0] x [1:7];
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) for (int i = 1; i <= 7; i++) x[i] <= '0;
    else if (we && rd != 0) x[rd] <= wd;
  always_comb begin
    r1 = '0;
    if (rs1 != 0) r1 = x[rs1];
    r2 = (rs2 == 0) ? '0 : (we && rs2 == rd) ? wd : x[rs2];
    fwd = we && rd == rs2 && |rs2;
  end
endmodule
