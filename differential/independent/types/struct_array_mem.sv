module struct_array_mem (
  input  logic clk, rst, alloc, hitinc,
  input  logic [1:0] idx,
  input  logic [3:0] tag,
  output logic found,
  output logic [1:0] where,
  output logic [2:0] cnt
);
  typedef struct packed { logic valid; logic [3:0] tag; logic [2:0] cnt; } ent_t;
  ent_t t [4];
  always_ff @(posedge clk) begin
    if (alloc) t[idx] <= '{valid: 1'b1, tag: tag, cnt: 3'd0};
    else if (hitinc && found) t[where].cnt <= t[where].cnt + 3'd1;
    if (rst) for (int i = 0; i < 4; i++) t[i] <= '0;
  end
  always_comb begin
    found = 1'b0;
    where = 2'd0;
    for (int i = 3; i >= 0; i--)
      if (t[i].valid && t[i].tag == tag) begin
        found = 1'b1;
        where = 2'(i);
      end
  end
  assign cnt = t[where].cnt;
endmodule
