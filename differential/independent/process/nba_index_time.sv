module nba_index_time (
  input  logic clk, rst,
  input  logic [1:0] step,
  input  logic [3:0] d,
  output logic [3:0] r0, r1, r2, r3,
  output logic [1:0] ptr
);
  logic [3:0] r [0:3];
  always @(posedge clk) begin
    if (rst) begin
      ptr = 0;
      r[0] <= 0; r[1] <= 1; r[2] <= 2; r[3] <= 3;
    end else begin
      r[ptr] <= d;
      ptr = ptr + step;
      r[ptr] <= r[ptr] + d;
      ptr = ptr + 2'd1;
    end
  end
  assign r0 = r[0]; assign r1 = r[1]; assign r2 = r[2]; assign r3 = r[3];
endmodule
