module fifo #(parameter W = 8, parameter A = 3) (
    input  logic clk, rst, push, pop,
    input  logic [W-1:0] din,
    output logic [W-1:0] dout,
    output logic full, empty
);
    logic [W-1:0] mem [0:(1<<A)-1];
    logic [A-1:0] wptr, rptr;
    logic [A:0] count;

    assign full = count == (1 << A);
    assign empty = count == 0;
    assign dout = mem[rptr];
    wire put = push & ~full;
    wire take = pop & ~empty;

    always_ff @(posedge clk) begin
        if (put) mem[wptr] <= din;
        if (rst) begin
            wptr <= 0;
            rptr <= 0;
            count <= 0;
        end else begin
            if (put) wptr <= wptr + 1;
            if (take) rptr <= rptr + 1;
            count <= count + put - take;
        end
    end
endmodule
