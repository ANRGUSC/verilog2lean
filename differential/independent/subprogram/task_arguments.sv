module task_arguments (
  input  logic [7:0] a, b,
  output logic [7:0] lo, hi, s, d, x
);
  task automatic order(inout logic [7:0] p, inout logic [7:0] q);
    logic [7:0] t;
    if (p > q) begin t = p; p = q; q = t; end
  endtask
  task automatic addsub(input logic [7:0] u, v, output logic [7:0] sum, diff);
    sum  = u + v;
    diff = u - v;
  endtask
  always_comb begin
    lo = a; hi = b;
    order(lo, hi);
    addsub(a, b, s, d);
    x = a;
    // input is copied in before outputs are copied out: x ends as (a + b) - b, then minus b again
    addsub(x, b, x, x);
    x = x + 8'd1;
  end
endmodule
