module gray #(parameter W = 8) (
    input logic [W-1:0] a_i,
    output logic [W-1:0] z_o
);
    assign z_o = a_i ^ (a_i >> 1);
endmodule
