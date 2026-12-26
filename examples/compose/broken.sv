// Blocks with a typical error each. No contract can be proved for them. For all but the last one, the
// tool shows a run that breaks the contract.

// Accepts words while it is full, and loses them.
module fifo_loses #(parameter W = 8, parameter A = 2) (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [W-1:0] in_data,
    output logic out_valid, input logic out_ready, output logic [W-1:0] out_data
);
    logic [W-1:0] mem [0:(1<<A)-1];
    logic [A-1:0] head, tail;
    logic [A:0] count;
    wire put = in_valid && count != (1 << A), take = out_valid && out_ready;
    assign in_ready = 1;
    assign out_valid = count != 0;
    assign out_data = mem[head];
    always_ff @(posedge clk) begin
        if (put) mem[tail] <= in_data;
        if (rst) begin
            head <= 0;
            tail <= 0;
            count <= 0;
        end else begin
            if (put) tail <= tail + 1;
            if (take) head <= head + 1;
            count <= count + put - take;
        end
    end
endmodule

// Shows the next word before the receiver has taken the last one.
module slot_hurries #(parameter W = 8) (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [W-1:0] in_data,
    output logic out_valid, input logic out_ready, output logic [W-1:0] out_data
);
    logic full;
    logic [W-1:0] word;
    assign in_ready = !full || out_ready;
    assign out_valid = full;
    assign out_data = word;
    always_ff @(posedge clk) begin
        if (in_valid) word <= in_data;
        if (rst) full <= 0;
        else if (in_ready) full <= in_valid;
    end
endmodule

// Prefers the first source without remembering what it has on offer.
module merge_forgets #(parameter W = 8) (
    input  logic clk, rst,
    input  logic a_valid, output logic a_ready, input logic [W-1:0] a_data,
    input  logic b_valid, output logic b_ready, input logic [W-1:0] b_data,
    output logic out_valid, input logic out_ready, output logic [W-1:0] out_data
);
    assign out_valid = a_valid || b_valid;
    assign out_data = a_valid ? a_data : b_data;
    assign a_ready = out_ready;
    assign b_ready = out_ready && !a_valid;
endmodule

// Prefers the first source, which can shut out the second one forever. It breaks no rule that a finite
// run could show, so the tool only reports that it found no proof.
module merge_unfair #(parameter W = 8) (
    input  logic clk, rst,
    input  logic a_valid, output logic a_ready, input logic [W-1:0] a_data,
    input  logic b_valid, output logic b_ready, input logic [W-1:0] b_data,
    output logic out_valid, input logic out_ready, output logic [W-1:0] out_data
);
    logic full;
    logic [W-1:0] word;
    wire free = !full || out_ready;
    assign a_ready = free;
    assign b_ready = free && !a_valid;
    assign out_valid = full;
    assign out_data = word;
    always_ff @(posedge clk) begin
        if (free) word <= a_valid ? a_data : b_data;
        if (rst) full <= 0;
        else if (free) full <= a_valid || b_valid;
    end
endmodule
