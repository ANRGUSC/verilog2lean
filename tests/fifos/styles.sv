// FIFOs in many styles. All are correct. tests/test_fifos.py says which get the queue theorem.
module fifo_wide_pointers #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A:0] w, r;
  assign empty = w == r; assign full = w[A] != r[A] && w[A-1:0] == r[A-1:0]; assign dout = mem[r[A-1:0]];
  always_ff @(posedge clk) begin
    if (push && !full) mem[w[A-1:0]] <= din;
    if (rst) begin w <= 0; r <= 0; end else begin if (push && !full) w <= w + 1; if (pop && !empty) r <= r + 1; end
  end
endmodule

module fifo_registered_flags #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A-1:0] w, r, wn, rn; logic f, e, fn, en;
  assign full = f; assign empty = e; assign dout = mem[r];
  always_comb begin
    wn = w; rn = r; fn = f; en = e;
    case ({push, pop})
      2'b01: if (!e) begin rn = r + 1; fn = 0; if (rn == w) en = 1; end
      2'b10: if (!f) begin wn = w + 1; en = 0; if (wn == r) fn = 1; end
      2'b11: if (e) begin wn = w + 1; en = 0; end else if (f) begin rn = r + 1; fn = 0; end else begin wn = w + 1; rn = r + 1; end
      default: ;
    endcase
  end
  always_ff @(posedge clk) begin
    if (push && !f) mem[w] <= din;
    if (rst) begin w <= 0; r <= 0; f <= 0; e <= 1; end else begin w <= wn; r <= rn; f <= fn; e <= en; end
  end
endmodule

module fifo_free_counter #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A-1:0] w, r; logic [A:0] free;
  assign empty = free == N; assign full = free == 0; assign dout = mem[r];
  always_ff @(posedge clk) begin
    if (push && !full) mem[w] <= din;
    if (rst) begin w <= 0; r <= 0; free <= N; end
    else begin
      if (push && !full) w <= w + 1;
      if (pop && !empty) r <= r + 1;
      free <= free - (push && !full) + (pop && !empty);
    end
  end
endmodule

module fifo_one_slot_free #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A-1:0] w, r; wire [A-1:0] wn = w + 1;
  assign empty = w == r; assign full = wn == r; assign dout = mem[r];
  always_ff @(posedge clk) begin
    if (push && !full) mem[w] <= din;
    if (rst) begin w <= 0; r <= 0; end else begin if (push && !full) w <= wn; if (pop && !empty) r <= r + 1; end
  end
endmodule

module fifo_shift_in #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A:0] n; integer k;
  assign empty = n == 0; assign full = n == N; assign dout = mem[n[A-1:0] - 1'b1];
  always_ff @(posedge clk) begin
    if (push && !full) begin mem[0] <= din; for (k = 1; k < N; k = k + 1) mem[k] <= mem[k-1]; end
    if (rst) n <= 0; else n <= n + (push && !full) - (pop && !empty);
  end
endmodule

module fifo_shift_out #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A:0] n; integer k; wire put = push && !full, take = pop && !empty;
  assign empty = n == 0; assign full = n == N; assign dout = mem[0];
  always_ff @(posedge clk) begin
    if (take) for (k = 0; k < N-1; k = k + 1) mem[k] <= mem[k+1];
    if (put) mem[n - take] <= din;
    if (rst) n <= 0; else n <= n + put - take;
  end
endmodule

module fifo_valid_bits #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [N-1:0] v; logic [A-1:0] w, r;
  assign empty = !v[r]; assign full = v[w]; assign dout = mem[r];
  always_ff @(posedge clk)
    if (rst) begin v <= 0; w <= 0; r <= 0; end
    else begin
      if (push && !full) begin mem[w] <= din; v[w] <= 1; w <= w + 1; end
      if (pop && !empty) begin v[r] <= 0; r <= r + 1; end
    end
endmodule

module fifo_output_stage #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A:0] w, r; logic [W-1:0] q; logic qv;
  wire some = w != r; wire load = some && (!qv || pop);
  assign empty = !qv; assign full = w[A] != r[A] && w[A-1:0] == r[A-1:0]; assign dout = q;
  always_ff @(posedge clk) begin
    if (push && !full) mem[w[A-1:0]] <= din;
    if (load) q <= mem[r[A-1:0]];
    if (rst) begin w <= 0; r <= 0; qv <= 0; end
    else begin if (push && !full) w <= w + 1; if (load) r <= r + 1; qv <= load || (qv && !pop); end
  end
endmodule

module fifo_bypass #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A-1:0] w, r; logic [A:0] n; wire put = push && !full, take = pop && !empty;
  assign empty = n == 0 && !push; assign full = n == N; assign dout = n == 0 ? din : mem[r];
  always_ff @(posedge clk) begin
    if (put) mem[w] <= din;
    if (rst) begin w <= 0; r <= 0; n <= 0; end
    else begin if (put) w <= w + 1; if (take) r <= r + 1; n <= n + put - take; end
  end
endmodule

module fifo_one_hot #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [N-1:0] w, r; logic [A:0] n; integer k; logic [W-1:0] q;
  wire put = push && !full, take = pop && !empty;
  assign empty = n == 0; assign full = n == N; assign dout = q;
  always_comb begin q = 0; for (k = 0; k < N; k = k + 1) q = q | (mem[k] & {W{r[k]}}); end
  always_ff @(posedge clk) begin
    for (k = 0; k < N; k = k + 1) if (put && w[k]) mem[k] <= din;
    if (rst) begin w <= 1; r <= 1; n <= 0; end
    else begin if (put) w <= {w[N-2:0], w[N-1]}; if (take) r <= {r[N-2:0], r[N-1]}; n <= n + put - take; end
  end
endmodule

module fifo_ready_after_pop #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A-1:0] w, r; logic [A:0] n; wire put = push && !full, take = pop && !empty;
  assign empty = n == 0; assign full = n == N && !pop; assign dout = mem[r];
  always_ff @(posedge clk) begin
    if (put) mem[w] <= din;
    if (rst) begin w <= 0; r <= 0; n <= 0; end
    else begin if (put) w <= w + 1; if (take) r <= r + 1; n <= n + put - take; end
  end
endmodule

module fifo_down_pointers #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A-1:0] w, r; logic [A:0] n; wire put = push && !full, take = pop && !empty;
  assign empty = n == 0; assign full = n == N; assign dout = mem[r];
  always_ff @(posedge clk) begin
    if (put) mem[w] <= din;
    if (rst) begin w <= N-1; r <= N-1; n <= 0; end
    else begin if (put) w <= w - 1; if (take) r <= r - 1; n <= n + put - take; end
  end
endmodule

module fifo_tail_and_count #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A-1:0] w; logic [A:0] n; wire [A-1:0] r = w - n[A-1:0];
  wire put = push && !full, take = pop && !empty;
  assign empty = n == 0; assign full = n == N; assign dout = mem[r];
  always_ff @(posedge clk) begin
    if (put) mem[w] <= din;
    if (rst) begin w <= 0; n <= 0; end else begin if (put) w <= w + 1; n <= n + put - take; end
  end
endmodule

module fifo_skid #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] a, b; logic av, bv; wire put = push && !full, take = pop && !empty;
  assign empty = !av; assign full = bv; assign dout = a;
  always_ff @(posedge clk)
    if (rst) begin av <= 0; bv <= 0; end
    else begin
      if (take) begin if (bv) begin a <= b; bv <= 0; end else begin av <= put; a <= din; end end
      else if (put) begin if (av) begin b <= din; bv <= 1; end else begin a <= din; av <= 1; end end
    end
endmodule

module fifo_trusting #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  logic [W-1:0] mem [0:N-1]; logic [A-1:0] w, r; logic [A:0] n;
  assign empty = n == 0; assign full = n == N; assign dout = mem[r];
  always_ff @(posedge clk) begin
    if (push) mem[w] <= din;
    if (rst) begin w <= 0; r <= 0; n <= 0; end
    else begin if (push) w <= w + 1; if (pop) r <= r + 1; n <= n + push - pop; end
  end
endmodule

module fifo_two_pushes_later #(parameter W = 8, parameter A = 2) (input logic clk, rst, push, pop, input logic [W-1:0] din,
  output logic [W-1:0] dout, output logic full, empty);
  localparam N = 1 << A;
  // The write happens one cycle after the request.
  logic [W-1:0] mem [0:N-1]; logic [A:0] w, r; logic [W-1:0] d; logic dv; wire [A:0] n = w - r;
  assign empty = w == r; assign full = n + dv >= N; assign dout = mem[r[A-1:0]];
  always_ff @(posedge clk) begin
    d <= din; if (dv) mem[w[A-1:0]] <= d;
    if (rst) begin w <= 0; r <= 0; dv <= 0; end
    else begin dv <= push && !full; if (dv) w <= w + 1; if (pop && !empty) r <= r + 1; end
  end
endmodule
