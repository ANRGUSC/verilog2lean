module case_inside (
  input  logic [7:0] a,
  input  logic signed [7:0] s,
  output logic [2:0] y,
  output logic hit, shit
);
  always_comb
    case (a) inside
      8'd0, 8'd255:      y = 3'd0;
      [8'd1:8'd15]:      y = 3'd1;
      8'b1???_0001:      y = 3'd2;
      [8'd10:8'd130]:    y = 3'd3;
      default:           y = 3'd4;
    endcase
  assign hit  = a inside {8'h41, [8'h61:8'h7A], 8'b1111_00??};
  assign shit = s inside {[-8'sd5:8'sd5]};
endmodule
