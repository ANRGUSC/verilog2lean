module gray_counter (
  input  logic clk, rst, en,
  output logic [3:0] gray, bin, back,
  output logic wrap
);
  logic [3:0] nxt;
  assign nxt = bin + en;
  always_ff @(posedge clk)
    if (rst) begin gray <= '0; bin <= '0; end
    else begin bin <= nxt; gray <= nxt ^ (nxt >> 1); end
  genvar i;
  generate for (i = 0; i < 4; i = i + 1) begin : g
    assign back[i] = ^(gray >> i);
  end endgenerate
  assign wrap = en & (gray == 4'b1000);
endmodule
