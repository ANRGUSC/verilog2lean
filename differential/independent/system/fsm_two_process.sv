module fsm_two_process (
  input  logic clk, rst_n, coin5, coin10, cancel,
  output logic vend, change, refund,
  output logic [1:0] credit
);
  typedef enum logic [1:0] {S0, S5, S10} st_t;
  st_t st, nx;
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) st <= S0; else st <= nx;
  always_comb begin
    nx = st;
    vend = 1'b0; change = 1'b0; refund = 1'b0;
    unique case (st)
      S0:
        if (coin10) nx = S10;
        else if (coin5) nx = S5;
      S5:
        if (cancel) begin nx = S0; refund = 1'b1; end
        else if (coin10) begin nx = S0; vend = 1'b1; end
        else if (coin5) nx = S10;
      S10:
        if (cancel) begin nx = S0; refund = 1'b1; end
        else if (coin10 | coin5) begin nx = S0; vend = 1'b1; change = coin10; end
      default: nx = S0;
    endcase
  end
  assign credit = st;
endmodule
