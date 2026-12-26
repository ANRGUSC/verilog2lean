module loop_index_shared (
  input  logic clk, rst, d,
  output logic [4:0] shift_nb, flood_b, shift_b
);
  integer i;
  always @(posedge clk)
    if (rst) begin
      shift_nb <= 0; flood_b = 0; shift_b = 0;
    end else begin
      shift_nb[0] <= d;
      flood_b[0] = d;
      for (i = 1; i < 5; i = i + 1) begin
        shift_nb[i] <= shift_nb[i-1];
        flood_b[i] = flood_b[i-1];
      end
      for (i = 4; i > 0; i = i - 1)
        shift_b[i] = shift_b[i-1];
      shift_b[0] = d;
    end
endmodule
