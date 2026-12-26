module restoring_divider (
  input  logic [7:0] n, d,
  output logic [7:0] q, r,
  output logic dz
);
  logic [8:0] rem;
  always_comb begin
    rem = '0;
    q = '0;
    for (int i = 7; i >= 0; i--) begin
      rem = {rem[7:0], n[i]};
      if (rem >= d) begin
        rem = rem - d;
        q[i] = 1'b1;
      end
    end
    r = rem[7:0];
    dz = ~|d;
  end
endmodule
