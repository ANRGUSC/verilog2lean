module fixture;
  bit clk, reset_i, load_i, step_i;
  bit [7:0] data_i;
  wire [7:0] prev_o, acc_o;
  guarded_pair_rtl dut(.*);
  integer cycle;
  initial for (cycle = 0; cycle < 256; cycle = cycle + 1) begin
    reset_i = cycle / 128;
    load_i = cycle / 4;
    step_i = cycle / 2;
    data_i = cycle * 23 + 12;
    #1 clk = 1;
    #1 $display("%0d %0d %0d", cycle, prev_o, acc_o);
    clk = 0;
  end
endmodule
