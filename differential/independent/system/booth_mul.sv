module booth_mul (
  input  logic signed [7:0] a, b,
  output logic signed [15:0] p
);
  logic [8:0] y;
  logic signed [15:0] acc, pp;
  always_comb begin
    y = {b, 1'b0};
    acc = '0;
    for (int i = 0; i < 4; i++) begin
      case (y[2*i +: 3])
        3'b001, 3'b010: pp = a;
        3'b011:         pp = a <<< 1;
        3'b100:         pp = -(a <<< 1);
        3'b101, 3'b110: pp = -a;
        default:        pp = '0;
      endcase
      acc = acc + (pp <<< (2*i));
    end
    p = acc;
  end
endmodule
