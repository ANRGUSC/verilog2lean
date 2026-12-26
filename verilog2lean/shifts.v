// Yosys folds a shift by a constant through a 32-bit signed number, so a count of
// 32'hffffffff shifts by one place the other way, and 33'h100000001 shifts by one.
// These rules split every count that may not fit. A count below 2^31 stays as it is.

module \$shl (A, B, Y);
  parameter A_SIGNED = 0;
  parameter B_SIGNED = 0;
  parameter A_WIDTH = 1;
  parameter B_WIDTH = 1;
  parameter Y_WIDTH = 1;
  input [A_WIDTH-1:0] A;
  input [B_WIDTH-1:0] B;
  output [Y_WIDTH-1:0] Y;
  parameter _TECHMAP_CONSTMSK_B_ = 0;
  parameter _TECHMAP_CONSTVAL_B_ = 0;
  localparam ZERO = _TECHMAP_CONSTMSK_B_ & ~_TECHMAP_CONSTVAL_B_;
  generate if (B_WIDTH <= 31)
    wire _TECHMAP_FAIL_ = 1;
  else if (&(ZERO >> 31 | ~({B_WIDTH{1'b1}} >> 31)))
    wire _TECHMAP_FAIL_ = 1;
  else begin
    wire [Y_WIDTH-1:0] near;
    \$shl #(.A_SIGNED(A_SIGNED), .B_SIGNED(0), .A_WIDTH(A_WIDTH), .B_WIDTH(31), .Y_WIDTH(Y_WIDTH)) small (.A(A), .B(B[30:0]), .Y(near));
    assign Y = |B[B_WIDTH-1:31] ? 0 : near;
  end endgenerate
endmodule

module \$sshl (A, B, Y);
  parameter A_SIGNED = 0;
  parameter B_SIGNED = 0;
  parameter A_WIDTH = 1;
  parameter B_WIDTH = 1;
  parameter Y_WIDTH = 1;
  input [A_WIDTH-1:0] A;
  input [B_WIDTH-1:0] B;
  output [Y_WIDTH-1:0] Y;
  parameter _TECHMAP_CONSTMSK_B_ = 0;
  parameter _TECHMAP_CONSTVAL_B_ = 0;
  localparam ZERO = _TECHMAP_CONSTMSK_B_ & ~_TECHMAP_CONSTVAL_B_;
  generate if (B_WIDTH <= 31)
    wire _TECHMAP_FAIL_ = 1;
  else if (&(ZERO >> 31 | ~({B_WIDTH{1'b1}} >> 31)))
    wire _TECHMAP_FAIL_ = 1;
  else begin
    wire [Y_WIDTH-1:0] near;
    \$sshl #(.A_SIGNED(A_SIGNED), .B_SIGNED(0), .A_WIDTH(A_WIDTH), .B_WIDTH(31), .Y_WIDTH(Y_WIDTH)) small (.A(A), .B(B[30:0]), .Y(near));
    assign Y = |B[B_WIDTH-1:31] ? 0 : near;
  end endgenerate
endmodule

module \$shr (A, B, Y);
  parameter A_SIGNED = 0;
  parameter B_SIGNED = 0;
  parameter A_WIDTH = 1;
  parameter B_WIDTH = 1;
  parameter Y_WIDTH = 1;
  input [A_WIDTH-1:0] A;
  input [B_WIDTH-1:0] B;
  output [Y_WIDTH-1:0] Y;
  parameter _TECHMAP_CONSTMSK_B_ = 0;
  parameter _TECHMAP_CONSTVAL_B_ = 0;
  localparam ZERO = _TECHMAP_CONSTMSK_B_ & ~_TECHMAP_CONSTVAL_B_;
  generate if (B_WIDTH <= 31)
    wire _TECHMAP_FAIL_ = 1;
  else if (&(ZERO >> 31 | ~({B_WIDTH{1'b1}} >> 31)))
    wire _TECHMAP_FAIL_ = 1;
  else begin
    wire [Y_WIDTH-1:0] near;
    \$shr #(.A_SIGNED(A_SIGNED), .B_SIGNED(0), .A_WIDTH(A_WIDTH), .B_WIDTH(31), .Y_WIDTH(Y_WIDTH)) small (.A(A), .B(B[30:0]), .Y(near));
    assign Y = |B[B_WIDTH-1:31] ? 0 : near;
  end endgenerate
endmodule

module \$sshr (A, B, Y);
  parameter A_SIGNED = 0;
  parameter B_SIGNED = 0;
  parameter A_WIDTH = 1;
  parameter B_WIDTH = 1;
  parameter Y_WIDTH = 1;
  input [A_WIDTH-1:0] A;
  input [B_WIDTH-1:0] B;
  output [Y_WIDTH-1:0] Y;
  parameter _TECHMAP_CONSTMSK_B_ = 0;
  parameter _TECHMAP_CONSTVAL_B_ = 0;
  localparam ZERO = _TECHMAP_CONSTMSK_B_ & ~_TECHMAP_CONSTVAL_B_;
  generate if (B_WIDTH <= 31)
    wire _TECHMAP_FAIL_ = 1;
  else if (&(ZERO >> 31 | ~({B_WIDTH{1'b1}} >> 31)))
    wire _TECHMAP_FAIL_ = 1;
  else begin
    wire [Y_WIDTH-1:0] near;
    \$sshr #(.A_SIGNED(A_SIGNED), .B_SIGNED(0), .A_WIDTH(A_WIDTH), .B_WIDTH(31), .Y_WIDTH(Y_WIDTH)) small (.A(A), .B(B[30:0]), .Y(near));
    assign Y = |B[B_WIDTH-1:31] ? {Y_WIDTH{A_SIGNED ? A[A_WIDTH-1] : 1'b0}} : near;
  end endgenerate
endmodule

module \$shift (A, B, Y);
  parameter A_SIGNED = 0;
  parameter B_SIGNED = 0;
  parameter A_WIDTH = 1;
  parameter B_WIDTH = 1;
  parameter Y_WIDTH = 1;
  input [A_WIDTH-1:0] A;
  input [B_WIDTH-1:0] B;
  output [Y_WIDTH-1:0] Y;
  parameter _TECHMAP_CONSTMSK_B_ = 0;
  parameter _TECHMAP_CONSTVAL_B_ = 0;
  localparam ZERO = _TECHMAP_CONSTMSK_B_ & ~_TECHMAP_CONSTVAL_B_;
  // A negative count shifts the other way.
  localparam SIGN = B_SIGNED;
  generate if (B_WIDTH <= 31 || (SIGN && B_WIDTH == 32))
    wire _TECHMAP_FAIL_ = 1;
  else if (!SIGN && &(ZERO >> 31 | ~({B_WIDTH{1'b1}} >> 31)))
    wire _TECHMAP_FAIL_ = 1;
  else if (SIGN) begin
    wire [Y_WIDTH-1:0] near;
    \$shift #(.A_SIGNED(A_SIGNED), .B_SIGNED(1), .A_WIDTH(A_WIDTH), .B_WIDTH(32), .Y_WIDTH(Y_WIDTH)) small (.A(A), .B(B[31:0]), .Y(near));
    assign Y = (&B[B_WIDTH-1:31] || !(|B[B_WIDTH-1:31])) ? near : 0;
  end
  else begin
    wire [Y_WIDTH-1:0] near;
    \$shift #(.A_SIGNED(A_SIGNED), .B_SIGNED(0), .A_WIDTH(A_WIDTH), .B_WIDTH(31), .Y_WIDTH(Y_WIDTH)) small (.A(A), .B(B[30:0]), .Y(near));
    assign Y = |B[B_WIDTH-1:31] ? 0 : near;
  end endgenerate
endmodule

module \$shiftx (A, B, Y);
  parameter A_SIGNED = 0;
  parameter B_SIGNED = 0;
  parameter A_WIDTH = 1;
  parameter B_WIDTH = 1;
  parameter Y_WIDTH = 1;
  input [A_WIDTH-1:0] A;
  input [B_WIDTH-1:0] B;
  output [Y_WIDTH-1:0] Y;
  parameter _TECHMAP_CONSTMSK_B_ = 0;
  parameter _TECHMAP_CONSTVAL_B_ = 0;
  localparam ZERO = _TECHMAP_CONSTMSK_B_ & ~_TECHMAP_CONSTVAL_B_;
  // A negative count shifts the other way.
  localparam SIGN = B_SIGNED;
  generate if (B_WIDTH <= 31 || (SIGN && B_WIDTH == 32))
    wire _TECHMAP_FAIL_ = 1;
  else if (!SIGN && &(ZERO >> 31 | ~({B_WIDTH{1'b1}} >> 31)))
    wire _TECHMAP_FAIL_ = 1;
  else if (SIGN) begin
    wire [Y_WIDTH-1:0] near;
    \$shiftx #(.A_SIGNED(A_SIGNED), .B_SIGNED(1), .A_WIDTH(A_WIDTH), .B_WIDTH(32), .Y_WIDTH(Y_WIDTH)) small (.A(A), .B(B[31:0]), .Y(near));
    assign Y = (&B[B_WIDTH-1:31] || !(|B[B_WIDTH-1:31])) ? near : {Y_WIDTH{1'bx}};
  end
  else begin
    wire [Y_WIDTH-1:0] near;
    \$shiftx #(.A_SIGNED(A_SIGNED), .B_SIGNED(0), .A_WIDTH(A_WIDTH), .B_WIDTH(31), .Y_WIDTH(Y_WIDTH)) small (.A(A), .B(B[30:0]), .Y(near));
    assign Y = |B[B_WIDTH-1:31] ? {Y_WIDTH{1'bx}} : near;
  end endgenerate
endmodule
