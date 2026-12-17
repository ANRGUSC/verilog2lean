// Exhaust the signed and mixed-sign operand space, including overflow.
module dut(
    input  wire signed [4:0] a,
    input  wire signed [2:0] b,
    input  wire        [2:0] u,
    output wire signed [8:0] sum, delta, product,
    output wire        [3:0] wrapped,
    output wire        [7:0] mixed,
    output wire        [5:0] comparisons,
    output wire        [7:0] reductions
);
    assign sum = a + b;
    assign delta = a - b;
    assign product = a * b;
    assign wrapped = -a + b;
    assign mixed = a + u;
    assign comparisons = {a < b, a <= b, a > b, a >= u, a == b, a != u};
    assign reductions = {&a, |b, ^u, ~^a, a && b, a || u, !a, ~|u};
endmodule
