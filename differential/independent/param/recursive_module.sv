module rm_count #(parameter N = 1) (input logic [N-1:0] a, output logic [3:0] n);
  if (N == 1) begin : g_one
    assign n = {3'b0, a};
  end else begin : g_split
    localparam L = N / 2;
    logic [3:0] x, y;
    rm_count #(.N(L))     lo (.a(a[L-1:0]), .n(x));
    rm_count #(.N(N - L)) hi (.a(a[N-1:L]), .n(y));
    assign n = x + y;
  end
endmodule
module recursive_module (input logic [10:0] a, output logic [3:0] n);
  rm_count #(.N(11)) u (.a(a), .n(n));
endmodule
