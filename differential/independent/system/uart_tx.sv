module uart_tx #(parameter DIV = 3) (
  input  logic clk, rst_n, send,
  input  logic [7:0] d,
  output logic txd, busy
);
  logic [10:0] sh;
  logic [3:0] left;
  logic [$clog2(DIV)-1:0] tick;
  assign txd = sh[0];
  assign busy = left != 0;
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) begin sh <= '1; left <= '0; tick <= '0; end
    else if (!busy) begin
      if (send) begin
        sh <= {1'b1, ~^d, d, 1'b0};
        left <= 4'd11;
        tick <= DIV - 1;
      end
    end else if (tick != 0) tick <= tick - 1'b1;
    else begin
      sh <= {1'b1, sh[10:1]};
      left <= left - 1'b1;
      tick <= DIV - 1;
    end
endmodule
