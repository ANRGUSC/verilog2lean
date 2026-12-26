module struct_layout (
  input  logic [15:0] raw,
  input  logic [3:0] n,
  output logic [15:0] built, patched, zeroed,
  output logic [2:0] op,
  output logic [4:0] rd,
  output logic bit9
);
  typedef struct packed { logic v; logic [4:0] idx; } reg_t;
  typedef struct packed {
    logic [2:0] op;
    reg_t rd;
    logic [2:0] pad;
    logic [3:0] imm;
  } ins_t;
  ins_t i, p, b;
  assign i = raw;
  assign op = i.op;
  assign rd = i.rd.idx;
  assign bit9 = i[9];
  assign b = '{op: 3'd5, rd: '{v: 1'b1, idx: {1'b0, n}}, pad: '0, imm: n};
  assign built = b;
  always_comb begin
    p = i;
    p.imm = p.imm + n;
    p.rd.v = ~p.rd.v;
    p.pad[1] = 1'b1;
  end
  assign patched = p;
  always_comb begin
    zeroed = raw;
    zeroed[$bits(reg_t) + 6 : 7] = '0;
  end
endmodule
