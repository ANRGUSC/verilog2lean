module casez_overlap (
  input  logic [4:0] r,
  output logic [2:0] g,
  output logic [1:0] k
);
  always_comb
    casez (r)
      5'b????1: g = 3'd1;
      5'b???1?: g = 3'd2;
      5'b??1??: g = 3'd3;
      5'b1zzzz: g = 3'd4;
      default:  g = 3'd0;
    endcase
  always_comb
    casez (r)
      5'b1?0??: k = 2'd1;
      5'b1????: k = 2'd2;
      5'b?????: k = 2'd3;
    endcase
endmodule
