// Values the source leaves open. The model must be able to match any of them.
module unknowns(input wire s, input wire [1:0] k, input wire [3:0] a, b, input wire [2:0] i,
                output wire [3:0] y, output reg [3:0] c, output wire bit_i);
    assign y = s ? a ^ b : 4'bxxxx;
    always @* case (k)
        2'd0: c = a;
        2'd1: c = b;
        2'd2: c = 4'bxx01;
        default: c = 4'bx;
    endcase
    assign bit_i = a[i];
endmodule
