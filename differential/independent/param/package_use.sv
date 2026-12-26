package pu_base;
  parameter int W = 6;
  localparam logic [W-1:0] MAGIC = 6'h2A;
  typedef logic [W-1:0] word_t;
  typedef enum logic [1:0] {ADD = 2'd1, SUB = 2'd2, XOR = 2'd3} op_t;
endpackage
package pu_ops;
  import pu_base::*;
  localparam int K = W * 2;
  function automatic word_t apply(input op_t op, input word_t a, b);
    case (op)
      ADD:     return a + b;
      SUB:     return a - b;
      XOR:     return a ^ b;
      default: return MAGIC;
    endcase
  endfunction
endpackage
module package_use import pu_base::*; (
  input  logic [1:0] op,
  input  logic [5:0] a, b,
  output logic [5:0] y, m,
  output logic [7:0] k
);
  import pu_ops::apply;
  localparam int W = 3;             // hides the imported W
  assign y = apply(op_t'(op), a, b);
  assign m = MAGIC ^ {W{2'b01}};
  assign k = pu_ops::K + pu_base::W + W;
endmodule
