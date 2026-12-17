module dut(
    input wire [66:0] a,
    input wire [34:0] b,
    output wire [101:0] product,
    output wire [67:0] sum,
    output wire [69:0] permuted
);
    assign product = a * b;
    assign sum = a + b;
    assign permuted = {b[31:0], a[66], a[36:0]};
endmodule
