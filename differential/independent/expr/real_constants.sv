module real_constants #(
  parameter real RATIO = 2.5,
  parameter real NEGR  = -2.5
) (
  input  logic [7:0] a,
  output logic [15:0] up, down, trunc, prod, bits
);
  localparam integer UP    = RATIO;
  localparam integer DOWN  = NEGR;
  localparam integer TRUNC = $rtoi(RATIO + 0.4);
  localparam integer PROD  = 1.3 * 10;
  localparam integer BITS  = $clog2(PROD * 5);
  assign up    = a + UP;
  assign down  = a + DOWN;
  assign trunc = a + TRUNC;
  assign prod  = a * PROD;
  assign bits  = BITS;
endmodule
