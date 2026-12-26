module packed_union (
  input  logic [15:0] raw,
  input  logic [7:0] b,
  input  logic s,
  output logic [15:0] y,
  output logic [7:0] exp,
  output logic sgn
);
  typedef union packed {
    logic [15:0] w;
    logic [1:0][7:0] by;
    struct packed { logic sign; logic [7:0] exp; logic [6:0] man; } f;
  } u_t;
  u_t u, v;
  assign u.w = raw;
  assign exp = u.f.exp;
  assign sgn = v.f.sign;
  always_comb begin
    v = u;
    v.by[s] = b;
    v.f.man[0] = 1'b1;
  end
  assign y = v.w;
endmodule
