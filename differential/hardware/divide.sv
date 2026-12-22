// Truncation toward zero, remainder sign, overflow and constant divisors.
module divide(input wire [5:0] a, input wire [3:0] b, input wire signed [5:0] s,
              input wire signed [3:0] t, output wire [5:0] q, r, output wire signed [6:0] sq, sr,
              output wire [5:0] tenth, output wire signed [5:0] third);
    assign q = a / b;
    assign r = a % b;
    assign sq = s / t;
    assign sr = s % t;
    assign tenth = a / 10;
    assign third = s / 3;
endmodule
