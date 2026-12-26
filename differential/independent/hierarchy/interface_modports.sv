interface im_bus #(parameter W = 4) (input logic clk);
  logic valid, ready;
  logic [W-1:0] data;
  logic fire;
  assign fire = valid & ready;
  modport src (input clk, output valid, data, input ready, fire);
  modport dst (input clk, valid, data, fire, output ready);
endinterface
module im_src (input logic rst, go, im_bus.src b);
  always_ff @(posedge b.clk)
    if (rst) begin b.valid <= 0; b.data <= 0; end
    else if (!b.valid) b.valid <= go;
    else if (b.fire) begin b.valid <= go; b.data <= b.data + 6'd5; end
endmodule
module im_dst (input logic rst, open, im_bus.dst b, output logic [7:0] sum);
  assign b.ready = open;
  always_ff @(posedge b.clk)
    if (rst) sum <= 0;
    else if (b.fire) sum <= sum + b.data;
endmodule
module interface_modports (
  input  logic clk, rst, go, open,
  output logic valid,
  output logic [5:0] data,
  output logic [7:0] sum
);
  im_bus #(.W(6)) bus (.clk(clk));
  im_src s (.rst, .go, .b(bus));
  im_dst d (.rst, .open, .b(bus), .sum);
  assign valid = bus.valid;
  assign data = bus.data;
endmodule
