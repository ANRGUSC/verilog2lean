module lfsr_crc (
  input  logic clk, rst_n, en,
  input  logic [7:0] d,
  output logic [7:0] lfsr, crc
);
  function automatic logic [7:0] step(input logic [7:0] c, input logic [7:0] b);
    logic [7:0] r;
    r = c ^ b;
    for (int i = 0; i < 8; i++) r = {r[6:0], 1'b0} ^ (r[7] ? 8'h07 : 8'h00);
    return r;
  endfunction
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) begin lfsr <= 8'h01; crc <= 8'h00; end
    else begin
      lfsr <= (lfsr >> 1) ^ (8'hB8 & {8{lfsr[0]}});
      if (en) crc <= step(crc, d);
    end
endmodule
