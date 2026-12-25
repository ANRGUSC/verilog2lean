module saturating_math (
  input  logic signed [7:0] a, b,
  output logic signed [7:0] sadd, ssub, absv,
  output logic [7:0] uadd,
  output logic ovf
);
  logic signed [8:0] t, u;
  logic [8:0] v;
  assign t = a + b;
  assign u = a - b;
  assign v = {1'b0, a} + {1'b0, b};
  assign ovf  = t[8] ^ t[7];
  assign sadd = ovf ? {t[8], {7{~t[8]}}} : t[7:0];
  always_comb
    if (u > 127) ssub = 8'sh7F;
    else if (u < -128) ssub = 8'sh80;
    else ssub = u[7:0];
  assign uadd = v[8] ? '1 : v[7:0];
  assign absv = (a == -8'sd128) ? 8'sd127 : (a < 0) ? -a : a;
endmodule
