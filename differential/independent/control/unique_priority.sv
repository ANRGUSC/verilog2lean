module unique_priority (
  input  logic [1:0] s,
  input  logic [2:0] r,
  input  logic [3:0] a, b, c, d,
  output logic [3:0] m,
  output logic [1:0] p,
  output logic [3:0] w
);
  always_comb
    unique case (s)
      2'd0: m = a;
      2'd1: m = b;
      2'd2: m = c;
      2'd3: m = d;
    endcase
  always_comb
    priority casez (r)
      3'b1??: p = 2'd3;
      3'b?1?: p = 2'd2;
      3'b??1: p = 2'd1;
      3'b000: p = 2'd0;
    endcase
  always_comb begin
    w = 4'd0;
    unique0 if (s == 2'd1) w = a + b;
    else if (s == 2'd2) w = c - d;
  end
endmodule
