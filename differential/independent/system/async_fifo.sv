module async_fifo (
  input  logic wclk, rclk, rst_n, push, pop,
  input  logic [3:0] din,
  output logic [3:0] dout,
  output logic full, empty
);
  logic [3:0] mem [0:3];
  logic [2:0] wb, wg, rb, rg, wg1, wg2, rg1, rg2;
  wire [2:0] wb_n = wb + (push & ~full);
  wire [2:0] rb_n = rb + (pop & ~empty);
  always_ff @(posedge wclk or negedge rst_n)
    if (!rst_n) {wb, wg, rg2, rg1} <= '0;
    else begin
      wb <= wb_n;
      wg <= wb_n ^ (wb_n >> 1);
      {rg2, rg1} <= {rg1, rg};
    end
  always_ff @(posedge wclk) if (push & ~full) mem[wb[1:0]] <= din;
  always_ff @(posedge rclk or negedge rst_n)
    if (!rst_n) {rb, rg, wg2, wg1} <= '0;
    else begin
      rb <= rb_n;
      rg <= rb_n ^ (rb_n >> 1);
      {wg2, wg1} <= {wg1, wg};
    end
  assign full  = wg == {~rg2[2:1], rg2[0]};
  assign empty = rg == wg2;
  assign dout  = empty ? '0 : mem[rb[1:0]];
endmodule
