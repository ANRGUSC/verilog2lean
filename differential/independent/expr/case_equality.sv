module case_equality (
  input  logic [3:0] a, b,
  output logic same, differ, never, always_diff, wild, notwild
);
  assign same        = a === b;
  assign differ      = a !== b;
  assign never       = a === 4'b1x01;
  assign always_diff = a !== 4'b00z0;
  assign wild        = a ==? 4'b1??0;
  assign notwild     = a !=? 4'b?x01;
endmodule
