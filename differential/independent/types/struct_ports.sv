package sp_pkg;
  typedef struct packed {
    logic [3:0] key;
    logic signed [5:0] val;
    logic last;
  } beat_t;
endpackage
module struct_ports (
  input  logic clk, rst, load,
  input  sp_pkg::beat_t i,
  output sp_pkg::beat_t o,
  output logic same,
  output logic [3:0] key
);
  always_ff @(posedge clk)
    if (rst) o <= '0;
    else if (load) o <= i;
    else begin
      o.val  <= o.val >>> 1;
      o.last <= o.last | (o.val < 0);
    end
  assign same = o == i;
  assign key = o.key;
endmodule
