module slot_skid #(parameter W = 8) (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [W-1:0] in_data,
    output logic out_valid, input logic out_ready, output logic [W-1:0] out_data
);
    logic first, second;
    logic [W-1:0] main, spare;
    assign in_ready = !second;
    assign out_valid = first;
    assign out_data = main;
    wire put = in_valid && in_ready, take = out_valid && out_ready;
    always_ff @(posedge clk) begin
        if (take || !first) main <= in_data;
        if (put) spare <= in_data;
        if (rst) begin
            first <= 0;
            second <= 0;
        end else if (take || !first) begin
            first <= second || put;
            second <= 0;
        end else if (put) second <= 1;
    end
endmodule
