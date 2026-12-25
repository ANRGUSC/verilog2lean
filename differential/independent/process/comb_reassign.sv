module comb_reassign (
  input  logic [3:0] a, b, c,
  output logic [3:0] y, mx, md,
  output logic changed
);
  logic [3:0] t;
  always_comb begin
    y = a;
    y = y + b;
    if (y > c) y = y - c;
    y[0] = y[3];
    changed = (y != a);
    // sort three values
    mx = a; md = b;
    if (mx < md) begin t = mx; mx = md; md = t; end
    if (mx < c)  begin t = mx; mx = c; md = t; end
    else if (md < c) md = c;
    t = '0;
  end
endmodule
