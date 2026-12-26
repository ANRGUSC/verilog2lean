module rom_case_vs_array (
  input  logic [2:0] a,
  output logic [6:0] y_arr, y_vec,
  output logic [6:0] y_case
);
  localparam logic [6:0] T [0:7] = '{7'd1, 7'd1, 7'd2, 7'd5, 7'd14, 7'd42, 7'd4, 7'd127};
  localparam logic [55:0] V = {7'd127, 7'd4, 7'd42, 7'd14, 7'd5, 7'd2, 7'd1, 7'd1};
  assign y_arr = T[a];
  assign y_vec = V[a*7 +: 7];
  always_comb
    case (a)
      0, 1: y_case = 1;
      2: y_case = 2;
      3: y_case = 5;
      4: y_case = 14;
      5: y_case = 42;
      6: y_case = 132;     // too large for seven bits
      default: y_case = '1;
    endcase
endmodule
