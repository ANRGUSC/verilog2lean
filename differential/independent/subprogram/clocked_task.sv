module clocked_task (
  input  logic clk, rst, push, pop,
  input  logic [3:0] d,
  output logic [3:0] s0, s1, s2,
  output logic [1:0] n
);
  task do_push;
    begin
      s0 <= d; s1 <= s0; s2 <= s1;
      if (n != 2'd3) n <= n + 2'd1;
    end
  endtask
  task do_pop;
    begin
      s0 <= s1; s1 <= s2; s2 <= 4'd0;
      if (n != 2'd0) n <= n - 2'd1;
    end
  endtask
  always @(posedge clk)
    if (rst) begin
      s0 <= 0; s1 <= 0; s2 <= 0; n <= 0;
    end else begin
      if (push) do_push;
      if (pop) do_pop;
    end
endmodule
