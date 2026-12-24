// A classic Wishbone slave that answers after two cycles, from a sampled copy of the request.
module wb #(parameter ONCE = 1) (
  input clk_i, input rst_i, input wb_cyc_i, input wb_stb_i, input wb_we_i, input [3:0] wb_adr_i, input [7:0] wb_dat_i,
  output reg wb_ack_o, output reg [7:0] wb_dat_o);
  reg taken; reg [7:0] store;
  always @(posedge clk_i)
    if (rst_i) begin taken <= 0; wb_ack_o <= 0; end
    else begin
      // With ONCE = 0 the copy from before the answer causes a second answer.
      taken <= wb_cyc_i && wb_stb_i && !(ONCE && (wb_ack_o || taken));
      wb_ack_o <= taken;
      if (taken && wb_we_i) store <= wb_dat_i;
      wb_dat_o <= store;
    end
endmodule
