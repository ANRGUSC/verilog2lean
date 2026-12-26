module x_assigned (
  input  logic [1:0] sel,
  input  logic [3:0] a, b,
  output logic [3:0] y, w,
  output logic [3:0] kept
);
  always_comb
    case (sel)
      2'd0: y = a;
      2'd1: y = b;
      2'd2: y = a ^ b;
      default: y = 'x;
    endcase
  assign w = (sel == 2'd3) ? 4'b10x1 : a;
  assign kept = (sel == 2'd3) ? 4'd0 : y;
endmodule
