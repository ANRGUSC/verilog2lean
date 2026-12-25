module while_repeat (
  input  logic [5:0] a,
  input  logic [2:0] n,
  output logic [2:0] ones,
  output logic [7:0] rep,
  output logic [2:0] digits
);
  logic [5:0] t, v;
  always_comb begin
    ones = '0;
    t = a;
    while (t != 0) begin
      t = t & (t - 6'd1);
      ones = ones + 3'd1;
    end
  end
  always_comb begin
    rep = {2'b0, a};
    repeat (n) rep = {rep[6:0], rep[7]};
  end
  always_comb begin
    digits = '0;
    v = a;
    do begin
      v = v >> 2;
      digits = digits + 3'd1;
    end while (v != 0);
  end
endmodule
