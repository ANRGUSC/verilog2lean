module side_variables (
  input  logic [3:0] a, b, c,
  output logic [5:0] acc,
  output logic [1:0] calls,
  output logic ovf
);
  function void clear();
    acc = '0; calls = '0; ovf = 1'b0;
  endfunction
  function void add(input logic [3:0] v);
    ovf   = ovf | (acc + v > 6'd31);
    acc   = acc + v;
    calls = calls + 2'd1;
  endfunction
  always_comb begin
    clear();
    add(a);
    if (acc[0]) add(b);
    add(c);
    if (ovf) acc = acc - 6'd32;
  end
endmodule
