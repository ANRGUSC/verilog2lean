// Shift amounts include every width boundary and exceed the data width.
module dut(
    input  wire signed [4:0] a,
    input  wire        [6:0] amount,
    output wire        [8:0] asr, lsr, lsl,
    output wire        [2:0] truncated,
    output wire        [4:0] narrow, narrow_lsr
);
    assign asr = a >>> amount;
    assign lsr = a >> amount;
    assign lsl = a << amount;
    assign truncated = a >>> amount;
    assign narrow = a << amount;
    assign narrow_lsr = a >> amount;
endmodule
