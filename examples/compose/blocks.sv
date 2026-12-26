// Blocks that pass words along with valid and ready. A word moves in each cycle in
// which both are high. Every block resets with rst, high, at the clock edge.

// A ring of words with two positions and a count.
module fifo_count #(parameter W = 8, parameter A = 3) (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [W-1:0] in_data,
    output logic out_valid, input logic out_ready, output logic [W-1:0] out_data
);
    logic [W-1:0] mem [0:(1<<A)-1];
    logic [A-1:0] head, tail;
    logic [A:0] count;
    wire put = in_valid && in_ready, take = out_valid && out_ready;
    assign in_ready = count != (1 << A);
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

// The same task without a count: the positions have one more bit.
module fifo_wrap #(parameter W = 8, parameter A = 3) (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [W-1:0] in_data,
    output logic out_valid, input logic out_ready, output logic [W-1:0] out_data
);
    logic [W-1:0] mem [0:(1<<A)-1];
    logic [A:0] rd, wr;
    assign out_valid = rd != wr;
    assign in_ready = !(rd[A] != wr[A] && rd[A-1:0] == wr[A-1:0]);
    assign out_data = mem[rd[A-1:0]];
    always_ff @(posedge clk) begin
        if (in_valid && in_ready) mem[wr[A-1:0]] <= in_data;
        if (rst) begin
            rd <= 0;
            wr <= 0;
        end else begin
            if (in_valid && in_ready) wr <= wr + 1;
            if (out_valid && out_ready) rd <= rd + 1;
        end
    end
endmodule

// One register. It takes a new word while the old one leaves, so in_ready depends
// on out_ready in the same cycle.
module slot_half #(parameter W = 8) (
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
        if (in_valid && in_ready) word <= in_data;
        if (rst) full <= 0;
        else if (in_ready) full <= in_valid;
    end
endmodule

// A skid buffer. Its in_ready comes from a register, which cuts the path from out_ready.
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
        if (take || !first) main <= second ? spare : in_data;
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

// Three times the word plus one, without a register.
module scale_wires #(parameter W = 8) (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [W-1:0] in_data,
    output logic out_valid, input logic out_ready, output logic [W+1:0] out_data
);
    assign out_valid = in_valid;
    assign in_ready = out_ready;
    assign out_data = in_data * 3 + 1;
endmodule

// The same function in two steps, with a register behind each.
module scale_steps #(parameter W = 8) (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [W-1:0] in_data,
    output logic out_valid, input logic out_ready, output logic [W+1:0] out_data
);
    logic one, two;
    logic [W+1:0] triple, sum;
    wire move = !two || out_ready;      // The second register takes a word.
    assign in_ready = !one || move;
    assign out_valid = two;
    assign out_data = sum;
    always_ff @(posedge clk) begin
        if (in_valid && in_ready) triple <= {2'b0, in_data} + {1'b0, in_data, 1'b0};
        if (move) sum <= triple + 1;
        if (rst) begin
            one <= 0;
            two <= 0;
        end else begin
            if (in_ready) one <= in_valid;
            if (move) two <= one;
        end
    end
endmodule

// Merges two streams. The source served last waits if both have a word. A word
// on offer stays on offer until it is taken, whatever arrives in the meantime.
module merge_turns #(parameter W = 8) (
    input  logic clk, rst,
    input  logic a_valid, output logic a_ready, input logic [W-1:0] a_data,
    input  logic b_valid, output logic b_ready, input logic [W-1:0] b_data,
    output logic out_valid, input logic out_ready, output logic [W-1:0] out_data
);
    logic last, locked, choice;
    wire pick = locked ? choice : a_valid && b_valid ? !last : b_valid;
    assign out_valid = pick ? b_valid : a_valid;
    assign out_data = pick ? b_data : a_data;
    assign a_ready = out_ready && !pick;
    assign b_ready = out_ready && pick;
    always_ff @(posedge clk) begin
        choice <= pick;
        if (rst) begin
            last <= 0;
            locked <= 0;
        end else begin
            locked <= out_valid && !out_ready;
            if (out_valid && out_ready) last <= pick;
        end
    end
endmodule

// The same task with a register for the output. The turn changes with each word.
module merge_register #(parameter W = 8) (
    input  logic clk, rst,
    input  logic a_valid, output logic a_ready, input logic [W-1:0] a_data,
    input  logic b_valid, output logic b_ready, input logic [W-1:0] b_data,
    output logic out_valid, input logic out_ready, output logic [W-1:0] out_data
);
    logic turn, full;
    logic [W-1:0] word;
    wire free = !full || out_ready;
    assign a_ready = free && (!turn || !b_valid);
    assign b_ready = free && !(a_ready && a_valid);
    assign out_valid = full;
    assign out_data = word;
    always_ff @(posedge clk) begin
        if (a_valid && a_ready) word <= a_data;
        else if (b_valid && b_ready) word <= b_data;
        if (rst) begin
            full <= 0;
            turn <= 0;
        end else begin
            if (free) full <= a_valid || b_valid;
            if (a_valid && a_ready) turn <= 1;
            else if (b_valid && b_ready) turn <= 0;
        end
    end
endmodule
