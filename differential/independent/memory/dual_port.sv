module dual_port (
  input  logic clk, rst, wea, web,
  input  logic [1:0] aa, ab,
  input  logic [3:0] da, db,
  output logic [3:0] qa, qb
);
  logic [3:0] mem [0:3];
  always_ff @(posedge clk) begin
    if (rst) begin
      foreach (mem[i]) mem[i] <= 4'd15 - 4'(i);
      qa <= '0; qb <= '0;
    end else begin
      if (wea) mem[aa] <= da;
      if (web) mem[ab] <= db;
      qa <= mem[aa];
      qb <= web ? db : mem[ab];
    end
  end
endmodule
