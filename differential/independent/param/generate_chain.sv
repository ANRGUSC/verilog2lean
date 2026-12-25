module generate_chain #(parameter N = 6) (
  input  logic [5:0] a, b,
  input  logic ci,
  output logic [5:0] s,
  output logic co,
  output logic [5:0] par
);
  genvar i;
  generate
    for (i = 0; i < N; i = i + 1) begin : bitcell
      wire cin, cout;
      if (i == 0) assign cin = ci;
      else        assign cin = bitcell[i-1].cout;
      assign s[i] = a[i] ^ b[i] ^ cin;
      assign cout = (a[i] & b[i]) | (cin & (a[i] ^ b[i]));
    end
    for (i = N - 1; i >= 0; i = i - 1) begin : p
      if (i == N - 1) begin : g assign par[i] = a[i]; end
      else begin : g assign par[i] = a[i] ^ par[i+1]; end
    end
  endgenerate
  assign co = bitcell[N-1].cout;
endmodule
