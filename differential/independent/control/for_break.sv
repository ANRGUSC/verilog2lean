module for_break (
  input  logic [7:0] a,
  input  logic [7:0] skip,
  output logic [3:0] first, last, seen,
  output logic found
);
  always_comb begin
    first = 4'd8;
    found = 1'b0;
    for (int i = 0; i < 8; i++)
      if (a[i]) begin
        first = 4'(i);
        found = 1'b1;
        break;
      end
  end
  always_comb begin
    last = 4'd8;
    for (int i = 7; i >= 0; i--) begin
      if (!a[i]) continue;
      last = 4'(i);
      break;
    end
  end
  always_comb begin
    seen = '0;
    for (int i = 0; i < 8; i++) begin
      if (skip[i]) continue;
      if (seen == 4'd3) break;
      seen += 4'(a[i]);
    end
  end
endmodule
