module skid_buffer (
  input  logic clk, rst, iv, ordy,
  input  logic [7:0] id,
  output logic irdy, ov,
  output logic [7:0] od
);
  logic [7:0] sd;
  logic sv;
  assign irdy = ~sv;
  always_ff @(posedge clk)
    if (rst) begin ov <= 0; sv <= 0; od <= '0; sd <= '0; end
    else begin
      if (!ov || ordy) begin
        ov <= sv | iv;
        od <= sv ? sd : iv ? id : 8'd0;
        sv <= 1'b0;
      end else if (iv && irdy) begin
        sd <= id;
        sv <= 1'b1;
      end
    end
endmodule
