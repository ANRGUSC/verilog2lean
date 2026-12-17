import Reader

open Verilog2Lean.NBA.Reader

namespace ReaderTests

def combine (stmt : String) : String :=
  "module reg_rtl(input bit clk, input bit e_i, input bit [7:0] x_i, " ++
  "output bit [7:0] y_o); always_ff @(posedge clk) " ++ stmt ++ " endmodule"

def valid (stmt : String) : Bool := (parse (combine stmt)).isSome

#guard valid "if (e_i) y_o <= (x_i + y_o); else y_o <= 8'd0;"
#guard valid "begin if ((x_i == y_o)) if (e_i) y_o <= x_i; else y_o <= ~y_o; end"
#guard valid "y_o <= ((x_i < 8'd17) ? (x_i - 8'd1) : (y_o * 8'd3));"
#guard valid "y_o <= ((~x_i & y_o) | (x_i ^ y_o));"
#guard !valid "if (missing_i) y_o <= x_i;"
#guard !valid "y_o <= x_i; always_ff @(posedge clk) y_o <= 8'd1;"
#guard !valid "y_o = x_i;"
#guard !valid "x_i <= y_o;"
#guard !valid "y_o <= e_i;"
#guard !valid "y_o <= 8'd256;"
#guard !valid "y_o <= 8'hff;"
#guard !valid "y_o <= (x_i + 1'd1);"
#guard !valid "y_o <= (x_i + 8'd1;"
#guard !valid "y_o <= (x_i / 8'd0);"
#guard !valid "y_o <= x_i; garbage"
#guard !valid "y_o <= x_i; endmodule module _more"
#guard !valid "if (x_i) y_o <= 8'd0;"
#guard !valid "if (clk) y_o <= x_i;"
#guard !valid "begin y_o <= ~x_i;"
#guard (parse "module _a(input bit clk, input bit _x, output bit _x); always_ff @(posedge clk) _x <= 1'd1; endmodule").isNone
#guard (parse "module _a(input bit clk, output bit _x); always_ff @(negedge clk) _x <= 1'd1; endmodule").isNone
end ReaderTests
