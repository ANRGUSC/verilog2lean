// Asynchronous set and clear on one flop, a set-dominant latch, a level latch.
module setreset(input wire clk, set, clr, d, en, output reg q, output reg l, output reg [1:0] m);
    always @(posedge clk or posedge clr or posedge set)
        if (clr) q <= 0; else if (set) q <= 1; else q <= d;
    always @* if (set) l = 1; else if (clr) l = 0;
    always @* if (en) m = {d, q};
endmodule
