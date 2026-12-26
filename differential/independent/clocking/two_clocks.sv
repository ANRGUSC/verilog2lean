module two_clocks (
  input  logic ca, cb, rst, req,
  output logic tog,
  output logic [2:0] sync,
  output logic [3:0] na, nb,
  output logic pulse
);
  always_ff @(posedge ca or posedge rst)
    if (rst) begin tog <= 0; na <= 0; end
    else begin
      na <= na + 1;
      if (req) tog <= ~tog;
    end
  always_ff @(posedge cb or posedge rst)
    if (rst) begin sync <= 0; nb <= 0; end
    else begin
      sync <= {sync[1:0], tog};
      if (pulse) nb <= nb + 1;
    end
  assign pulse = sync[2] ^ sync[1];
endmodule
