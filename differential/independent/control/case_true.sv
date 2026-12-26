module case_true (
  input  logic [7:0] a,
  output logic [2:0] y,
  output logic [1:0] z,
  output logic [1:0] w
);
  always_comb
    case (1'b1)
      a < 8'd10:  y = 3'd1;
      a[7]:       y = 3'd2;
      ^a:         y = 3'd3;
      a[3] & a[2]: y = 3'd4;
      default:    y = 3'd5;
    endcase
  always_comb
    case (a[1:0])
      2'd1:    z = 2'd3;
      default: z = 2'd0;
      2'd2:    z = 2'd1;
      2'd1:    z = 2'd2;
    endcase
  always_comb begin
    w = 2'd2;
    case (a[5:4])
      2'd0: ;
      2'd1: w = 2'd1;
      2'd3: begin end
      default: w = 2'd3;
    endcase
  end
endmodule
