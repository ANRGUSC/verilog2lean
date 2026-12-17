// The old values of both registers must remain visible throughout one edge.
module dut(
    input  wire clk, reset_n, enable, swap, bypass,
    input  wire [8:0] data_in,
    output reg [8:0] x, y,
    output reg [3:0] count,
    output wire [8:0] visible
);
    always @(posedge clk) begin
        if (!reset_n) begin
            x <= 9'h1f2;
            y <= 9'h056;
            count <= 4'hc;
        end else if (enable) begin
            count <= count + 4'd1;
            x <= swap ? y : (x + data_in);
            y <= x;
        end
    end
    assign visible = bypass ? data_in : (x ^ y);
endmodule
