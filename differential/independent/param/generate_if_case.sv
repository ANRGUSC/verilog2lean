module gi_unit #(parameter W = 8, parameter MODE = 0) (
  input logic [W-1:0] a, output logic [W-1:0] y
);
  generate
    if (W > 4) begin : g_wide
      wire [W-5:0] top = a[W-1:4];
      if (MODE == 0) assign y = {a[3:0], top};
      else begin : g_m
        assign y = {top, 4'h0} | W'(MODE);
      end
    end else case (MODE)
      0:       assign y = ~a;
      1, 2:    assign y = a << MODE;
      default: assign y = '1;
    endcase
  endgenerate
endmodule
module generate_if_case (
  input  logic [7:0] a,
  output logic [7:0] w0, w5,
  output logic [3:0] n0, n1, n2, n3
);
  gi_unit #(8, 0) u0 (a, w0);
  gi_unit #(8, 5) u1 (a, w5);
  gi_unit #(4, 0) u2 (a[3:0], n0);
  gi_unit #(4, 1) u3 (a[3:0], n1);
  gi_unit #(4, 2) u4 (a[3:0], n2);
  gi_unit #(4, 3) u5 (a[3:0], n3);
endmodule
