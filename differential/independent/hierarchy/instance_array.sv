module ia_cell (input wire [1:0] d, input wire inv, output wire [1:0] q);
  assign q = {d[0], d[1]} ^ {2{inv}};
endmodule
module instance_array (
  input  wire [7:0] d,
  input  wire inv,
  input  wire [3:0] each,
  output wire [7:0] q, r, asc
);
  ia_cell u [3:0] (.d(d), .inv(inv), .q(q));
  ia_cell v [3:0] (.d(d), .inv(each), .q(r));
  ia_cell w [0:3] (.d(d), .inv(each), .q(asc));
endmodule
