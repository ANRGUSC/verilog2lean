module fsm_onehot (
  input  logic clk, rst, x,
  output logic hit,
  output logic [4:0] state
);
  localparam I = 0, A = 1, B = 2, C = 3, D = 4;
  logic [4:0] s, n;
  always_ff @(posedge clk) if (rst) s <= 5'b1 << I; else s <= n;
  always_comb begin
    n = '0;
    case (1'b1)
      s[I]: if (x) n[A] = 1; else n[I] = 1;
      s[A]: if (x) n[A] = 1; else n[B] = 1;
      s[B]: if (x) n[C] = 1; else n[I] = 1;
      s[C]: if (x) n[D] = 1; else n[B] = 1;
      s[D]: if (x) n[A] = 1; else n[B] = 1;
    endcase
  end
  assign hit = s[D];
  assign state = s;
endmodule
