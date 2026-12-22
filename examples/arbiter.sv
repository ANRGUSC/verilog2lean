// A one-hot arbiter with a bounded grant timer and embedded assertions.
module arbiter(input wire clk, rst_n, input wire [2:0] request, input wire [31:0] payload,
               output reg [2:0] grant, output reg [3:0] age, output reg [31:0] held);
    reg [1:0] phase;
    localparam IDLE = 0, SERVE = 1, DRAIN = 2;
    always @(posedge clk) begin
        if (!rst_n) begin
            phase <= IDLE;
            grant <= 0;
            age <= 0;
        end else case (phase)
            IDLE: if (|request) begin
                phase <= SERVE;
                grant <= request[0] ? 3'b001 : request[1] ? 3'b010 : 3'b100;
                held <= payload;
                age <= 0;
            end
            SERVE: if (age == 9 || (request & grant) == 0) begin
                phase <= DRAIN;
                grant <= 0;
            end else age <= age + 1;
            DRAIN: phase <= IDLE;
            default: phase <= IDLE;
        endcase
    end
    always @(posedge clk) if (rst_n) begin
        single_grant: assert ((grant & (grant - 1)) == 0);
        granted_only_while_serving: assert ((grant != 0) == (phase == SERVE));
        bounded: assert (age <= 9);
    end
endmodule
