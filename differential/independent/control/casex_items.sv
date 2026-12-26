module casex_items (
  input  logic [3:0] op,
  output logic [2:0] y
);
  always @*
    casex (op)
      4'b00xx, 4'b110z: y = 3'd1;
      4'bx01x:          y = 3'd2;
      4'b01?0:          y = 3'd3;
      4'b1xx1:          y = 3'd4;
      default:          y = 3'd7;
    endcase
endmodule
