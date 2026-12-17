module guarded_pair_rtl(
  input bit clk,
  input bit reset_i,
  input bit load_i,
  input bit step_i,
  input bit [7:0] data_i,
  output bit [7:0] prev_o,
  output bit [7:0] acc_o
);
  always_ff @(posedge clk) begin
    if (step_i) acc_o <= (acc_o + 8'd1);
    if (load_i) acc_o <= data_i;
    prev_o <= acc_o;
    if (reset_i) begin
      acc_o <= 8'd0;
      prev_o <= 8'd0;
    end
  end
endmodule
