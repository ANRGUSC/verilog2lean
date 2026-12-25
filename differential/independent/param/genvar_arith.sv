module genvar_arith (
  input  logic [31:0] d,
  output logic [9:0] total,
  output logic [31:0] rev4,
  output logic [4:0] marks,
  output logic [7:0] x
);
  logic [9:0] node [1:15];
  for (genvar l = 0; l < 8; l++) begin : leaf
    assign node[8 + l] = d[l*4 +: 4];
  end
  for (genvar n = 7; n > 0; n--) begin : inner
    assign node[n] = node[2*n] + node[2*n + 1];
  end
  assign total = node[1];
  for (genvar w = 0; w < 8; w += 2)
    for (genvar b = 0; b < 8; b++)
      assign rev4[w*4 + b] = d[w*4 + 7 - b];
  for (genvar k = 1; k < 32; k = k * 2)
    if (k == 1 || k == 4 || k == 16) assign marks[$clog2(k)] = d[k];
    else assign marks[$clog2(k)] = ~d[k];
  for (genvar i = 0; i < 2**3; i = i + 1)
    assign x[i] = ^(d & (32'h01010101 << i));
endmodule
