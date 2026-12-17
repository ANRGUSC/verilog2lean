module packing(input [7:0] a, b, c, d, input [1:0] n, output [7:0] q);
    wire [31:0] x = {a,b,c,d};
    assign q = x[n * 8 +: 8];
endmodule
