module if_on_x (
  input  logic clk, load, m,
  input  logic [3:0] a, b,
  output logic [3:0] y_if, y_case,
  output logic known
);
  logic mode;
  always_ff @(posedge clk) if (load) mode <= m;
  always_comb if (mode) y_if = a; else y_if = b;
  always_comb
    case (mode)
      1'b0: y_case = a;
      1'b1: y_case = b;
      default: y_case = 4'd0;
    endcase
  assign known = (mode === 1'b1) || (mode === 1'b0);
endmodule
