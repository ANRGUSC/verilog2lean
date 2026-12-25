module enum_values (
  input  logic [2:0] sel,
  input  logic [2:0] raw,
  output logic [7:0] v, w,
  output logic is_c
);
  typedef enum logic [2:0] {A, B = 3'd3, C, D = 3'd6, E} e_t;
  typedef enum {NEG = -2, MINUS, ZERO, POS = 9, TEN} i_t;
  e_t e;
  always_comb
    case (sel)
      3'd0: e = A;
      3'd1: e = B;
      3'd2: e = C;
      3'd3: e = D;
      default: e = E;
    endcase
  assign v = e;
  assign is_c = raw == C;
  always_comb
    case (sel)
      3'd0: w = NEG;
      3'd1: w = MINUS;
      3'd2: w = ZERO;
      3'd3: w = POS;
      default: w = TEN + e;
    endcase
endmodule
