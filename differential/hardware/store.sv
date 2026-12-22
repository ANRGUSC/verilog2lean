// Eleven words from address 2, two write ports in one process, byte lanes.
module store(input wire clk, input wire [1:0] lanes, input wire second,
             input wire [3:0] wa, wb, ra, input wire [5:0] d, e,
             output reg [5:0] q, output wire [5:0] now, output wire [7:0] fixed);
    reg [5:0] cells [2:12];
    reg [7:0] rom [0:3];
    integer i;
    initial begin
        for (i = 2; i < 13; i = i+1) cells[i] = i * 5;
        rom[0] = 8'h11; rom[1] = 8'h22; rom[2] = 8'hc3; rom[3] = 8'h84;
    end
    always @(posedge clk) begin
        q <= cells[ra];
        if (lanes[0]) cells[wa][2:0] <= d[2:0];
        if (lanes[1]) cells[wa][5:3] <= d[5:3];
        if (second) cells[wb] <= e;
    end
    assign now = cells[ra];
    assign fixed = rom[ra[1:0]];
endmodule
