module deserialiser (
  input  logic clk, rst, frame, sd,
  output logic [4:0] word,
  output logic valid, rose
);
  logic [3:0] sh;
  logic [2:0] n;
  logic f_q;
  assign rose = frame & ~f_q;
  always_ff @(posedge clk) begin
    f_q <= frame;
    valid <= 1'b0;
    if (rst) begin
      {sh, n, word} <= '0;
      f_q <= 1'b1;
    end else if (frame) begin
      sh <= {sh[2:0], sd};
      n <= rose ? 3'd1 : (n == 3'd5) ? 3'd1 : n + 3'd1;
      if (!rose && n == 3'd4) begin
        word <= {sh, sd};
        valid <= 1'b1;
      end
    end
  end
endmodule
