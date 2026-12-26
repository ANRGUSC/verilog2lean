module signed_struct (
  input  logic [7:0] raw,
  output logic [15:0] whole_s, whole_u, mem_s, mem_u, mixed,
  output logic neg_s, neg_u
);
  typedef struct packed signed { logic signed [3:0] a; logic [3:0] b; } s_t;
  typedef struct packed { logic signed [3:0] a; logic [3:0] b; } u_t;
  s_t s;
  u_t u;
  assign s = raw;
  assign u = raw;
  assign whole_s = s;
  assign whole_u = u;
  assign mem_s   = u.a;
  assign mem_u   = u.b;
  assign mixed   = u.a + u.b;
  assign neg_s   = s < 0;
  assign neg_u   = u < 0;
endmodule
