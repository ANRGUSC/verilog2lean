// A latch-based clock gate, a ripple divider and an asynchronous clear.
module gated(input wire clk, enable, clear_n, input wire [3:0] d,
             output reg [3:0] q, output reg [2:0] slow, output wire tick);
    reg held;
    always @* if (!clk) held = enable;
    wire gclk = clk & held;
    always @(posedge gclk or negedge clear_n)
        if (!clear_n) q <= 0; else q <= d;
    reg half;
    always @(posedge clk or negedge clear_n)
        if (!clear_n) half <= 0; else half <= !half;
    always @(posedge half or negedge clear_n)
        if (!clear_n) slow <= 0; else slow <= slow + 1;
    assign tick = clk & slow[0];
endmodule
