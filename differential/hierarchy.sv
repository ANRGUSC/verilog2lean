module lane #(parameter W = 3) (
    input wire [W-1:0] x, y,
    input wire choose,
    output wire [W-1:0] result
);
    wire [W-1:0] rotated = {x[W-2:0], x[W-1]};
    assign result = choose ? (y ^ rotated) : (x & ~y);
endmodule

module dut(
    input wire [23:0] a, b,
    input wire [7:0] choose,
    output wire [23:0] packed_lanes,
    output wire [4:0] extra,
    output wire [36:0] rearranged
);
    for (genvar i = 0; i < 8; i = i+1) begin : lanes
        lane #(.W(3)) cell_i(a[i*3+:3], b[i*3+:3], choose[i], packed_lanes[i*3+:3]);
    end
    lane #(.W(5)) wide(a[6:2], b[9:5], choose[0], extra);
    assign rearranged = {{2{extra}}, packed_lanes, a[2:0]};
endmodule
