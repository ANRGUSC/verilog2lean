module sync_fifo #(parameter DEPTH = 5) (
  input  logic clk, rst_n, push, pop,
  input  logic [3:0] din,
  output logic [3:0] dout,
  output logic full, empty,
  output logic [2:0] count
);
  localparam PW = $clog2(DEPTH);
  logic [3:0] mem [0:DEPTH-1];
  logic [PW-1:0] rp, wp;
  wire do_push = push & (~full | pop);
  wire do_pop  = pop & ~empty;
  function automatic [PW-1:0] nxt(input [PW-1:0] p);
    nxt = (p == DEPTH - 1) ? 0 : p + 1;
  endfunction
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) begin rp <= 0; wp <= 0; count <= 0; end
    else begin
      if (do_push) wp <= nxt(wp);
      if (do_pop) rp <= nxt(rp);
      case ({do_push, do_pop})
        2'b10: count <= count + 1;
        2'b01: count <= count - 1;
        default: ;
      endcase
    end
  always_ff @(posedge clk) if (do_push) mem[wp] <= din;
  assign full  = count == DEPTH;
  assign empty = count == 0;
  assign dout  = empty ? 4'h0 : mem[rp];
endmodule
