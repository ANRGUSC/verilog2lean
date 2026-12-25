module function_basics (
  input  logic [7:0] a,
  input  logic signed [3:0] s,
  output logic [7:0] y_trunc, y_early, y_name,
  output logic [11:0] y_sign, y_unsign, y_argext
);
  function automatic logic [7:0] sq4(input logic [3:0] x);
    return x * x;
  endfunction
  function automatic logic [7:0] clamp(input logic [7:0] x);
    if (x > 8'd200) return 8'd200;
    if (x < 8'd20) return 8'd20;
    clamp = x;
    clamp[0] = 1'b0;
  endfunction
  function automatic signed [3:0] neg_s(input signed [3:0] x);
    neg_s = -x;
  endfunction
  function automatic [3:0] neg_u(input signed [3:0] x);
    neg_u = -x;
  endfunction
  function automatic logic signed [11:0] pass(input logic signed [11:0] x);
    return x;
  endfunction
  assign y_trunc  = sq4(a);
  assign y_early  = clamp(a);
  assign y_name   = sq4(clamp(a) >> 4) + 8'd1;
  assign y_sign   = neg_s(s);
  assign y_unsign = neg_u(s);
  assign y_argext = pass(s);
endmodule
