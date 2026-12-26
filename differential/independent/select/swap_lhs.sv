module swap_lhs (
  input  logic clk, rst,
  input  logic [1:0] op, n,
  input  logic [3:0] v,
  output logic [15:0] q,
  output logic f
);
  always_ff @(posedge clk)
    if (rst) {f, q} <= 17'h01234;
    else case (op)
      2'd0: {q[7:0], q[15:8]} <= q;
      2'd1: {f, q} <= {q, f};
      2'd2: q[n*4 +: 4] <= v;
      2'd3: {q[n*4 +: 4], f} <= {v ^ q[n*4 +: 4], ^v};
    endcase
endmodule
