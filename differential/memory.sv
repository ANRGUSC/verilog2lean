module dut(
    input wire clk, reset_n,
    input wire [1:0] write_en,
    input wire [1:0] read_addr, write_addr,
    input wire [7:0] data_in,
    output reg [7:0] sampled,
    output wire [7:0] live
);
    reg [7:0] cells [0:3];
    always @(posedge clk) begin
        if (!reset_n) begin
            sampled <= 0;
            cells[0] <= 8'h3a;
            cells[1] <= 8'hb5;
            cells[2] <= 8'h07;
            cells[3] <= 8'h8c;
        end else begin
            sampled <= cells[read_addr];
            if (write_en[0]) cells[write_addr][3:0] <= data_in[3:0];
            if (write_en[1]) cells[write_addr][7:4] <= data_in[7:4];
        end
    end
    assign live = cells[read_addr];
endmodule
