module case_sizing (
  input  logic [3:0] a, b,
  input  logic signed [3:0] s,
  output logic [1:0] y_sum, y_neg, y_mix, y_x
);
  always_comb
    case (a + b)
      4'd0:    y_sum = 2'd1;
      5'd16:   y_sum = 2'd2;
      5'd30:   y_sum = 2'd3;
      default: y_sum = 2'd0;
    endcase
  always_comb
    case (s)
      -1:      y_neg = 2'd1;
      -8:      y_neg = 2'd2;
      7:       y_neg = 2'd3;
      default: y_neg = 2'd0;
    endcase
  always_comb
    case (s)
      -1:      y_mix = 2'd1;
      5'd15:   y_mix = 2'd2;
      default: y_mix = 2'd0;
    endcase
  always_comb
    case (a)
      4'b1x01: y_x = 2'd1;
      4'b1001: y_x = 2'd2;
      4'b000z: y_x = 2'd3;
      default: y_x = 2'd0;
    endcase
endmodule
