// Two systems made of the blocks in blocks.sv. Parameters choose the implementations.

// sender -> fifo -> scale -> slot -> receiver
module pipeline #(parameter W = 8, parameter A = 3, parameter FIFO = 0, parameter SCALE = 0, parameter SLOT = 0) (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [W-1:0] in_data,
    output logic out_valid, input logic out_ready, output logic [W+1:0] out_data
);
    logic v1, r1, v2, r2;
    logic [W-1:0] d1;
    logic [W+1:0] d2;
    generate
        if (FIFO == 0) begin : fifo
            fifo_count #(.W(W), .A(A)) block (.clk, .rst, .in_valid, .in_ready, .in_data, .out_valid(v1), .out_ready(r1), .out_data(d1));
        end else begin : fifo
            fifo_wrap #(.W(W), .A(A)) block (.clk, .rst, .in_valid, .in_ready, .in_data, .out_valid(v1), .out_ready(r1), .out_data(d1));
        end
        if (SCALE == 0) begin : scale
            scale_wires #(.W(W)) block (.clk, .rst, .in_valid(v1), .in_ready(r1), .in_data(d1), .out_valid(v2), .out_ready(r2), .out_data(d2));
        end else begin : scale
            scale_steps #(.W(W)) block (.clk, .rst, .in_valid(v1), .in_ready(r1), .in_data(d1), .out_valid(v2), .out_ready(r2), .out_data(d2));
        end
        if (SLOT == 0) begin : slot
            slot_half #(.W(W+2)) block (.clk, .rst, .in_valid(v2), .in_ready(r2), .in_data(d2), .out_valid, .out_ready, .out_data);
        end else begin : slot
            slot_skid #(.W(W+2)) block (.clk, .rst, .in_valid(v2), .in_ready(r2), .in_data(d2), .out_valid, .out_ready, .out_data);
        end
    endgenerate
endmodule

// two senders -> a fifo each -> merge -> scale -> slot -> receiver
module funnel #(parameter W = 8, parameter A = 2, parameter MERGE = 0) (
    input  logic clk, rst,
    input  logic a_valid, output logic a_ready, input logic [W-1:0] a_data,
    input  logic b_valid, output logic b_ready, input logic [W-1:0] b_data,
    output logic out_valid, input logic out_ready, output logic [W+1:0] out_data
);
    logic v1, r1, v2, r2, v3, r3, v4, r4;
    logic [W-1:0] d1, d2, d3;
    logic [W+1:0] d4;
    fifo_count #(.W(W), .A(A)) one (.clk, .rst, .in_valid(a_valid), .in_ready(a_ready), .in_data(a_data), .out_valid(v1), .out_ready(r1), .out_data(d1));
    fifo_wrap  #(.W(W), .A(A)) two (.clk, .rst, .in_valid(b_valid), .in_ready(b_ready), .in_data(b_data), .out_valid(v2), .out_ready(r2), .out_data(d2));
    generate
        if (MERGE == 0) begin : merge
            merge_turns #(.W(W)) block (.clk, .rst, .a_valid(v1), .a_ready(r1), .a_data(d1), .b_valid(v2), .b_ready(r2), .b_data(d2),
                                        .out_valid(v3), .out_ready(r3), .out_data(d3));
        end else begin : merge
            merge_register #(.W(W)) block (.clk, .rst, .a_valid(v1), .a_ready(r1), .a_data(d1), .b_valid(v2), .b_ready(r2), .b_data(d2),
                                           .out_valid(v3), .out_ready(r3), .out_data(d3));
        end
    endgenerate
    scale_steps #(.W(W)) scale (.clk, .rst, .in_valid(v3), .in_ready(r3), .in_data(d3), .out_valid(v4), .out_ready(r4), .out_data(d4));
    slot_skid #(.W(W+2)) slot (.clk, .rst, .in_valid(v4), .in_ready(r4), .in_data(d4), .out_valid, .out_ready, .out_data);
endmodule
