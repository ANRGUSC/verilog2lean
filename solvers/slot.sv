// One-entry elastic buffer. A consumer and producer may transfer together.
module slot(input clk, input reset, input send, input data, input take,
            output ready, output reg valid = 0, output reg payload = 0);
    assign ready = !valid || take;
    always @(posedge clk) begin
        if (reset) begin
            valid <= 0;
            payload <= 0;
        end else if (ready) begin
            valid <= send;
            if (send) payload <= data;
        end
    end
endmodule
