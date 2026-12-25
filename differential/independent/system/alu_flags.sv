module alu_flags (
  input  logic [2:0] op,
  input  logic [7:0] a, b,
  output logic [7:0] y,
  output logic c, v, z, n
);
  localparam ADD = 3'd0, SUB = 3'd1, SLT = 3'd2, SLTU = 3'd3, SRA = 3'd4, SRL = 3'd5, NORR = 3'd6;
  always_comb begin
    {c, v} = '0;
    case (op)
      ADD: begin
        {c, y} = a + b;
        v = (a[7] == b[7]) && (y[7] != a[7]);
      end
      SUB: begin
        {c, y} = {1'b0, a} - {1'b0, b};
        v = (a[7] != b[7]) && (y[7] != a[7]);
      end
      SLT:  y = $signed(a) < $signed(b);
      SLTU: y = a < b;
      SRA:  y = $signed(a) >>> b[2:0];
      SRL:  y = a >> b[2:0];
      NORR: y = ~(a | b);
      default: y = b;
    endcase
    z = y == '0;
    n = y[7];
  end
endmodule
