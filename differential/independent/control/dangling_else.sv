module dangling_else (
  input  logic a, b, c,
  output logic [1:0] y, z, w
);
  always_comb begin
    y = 2'd0;
    if (a)
      if (b) y = 2'd1;
    else y = 2'd2;
  end
  always_comb begin
    z = 2'd0;
    if (a) begin
      if (b) z = 2'd1;
    end else z = 2'd2;
  end
  always_comb begin
    w = 2'd0;
    if (a) if (b) w = 2'd1; else if (c) w = 2'd2; else w = 2'd3;
  end
endmodule
