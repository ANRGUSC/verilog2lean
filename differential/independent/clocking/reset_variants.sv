module reset_variants (
  input  logic clk, srst, srst_n, arst, arst_n,
  input  logic [3:0] d,
  output logic [3:0] qs, qsn, qa, qan
);
  always_ff @(posedge clk) if (srst) qs <= 4'h1; else qs <= qs + d;
  always_ff @(posedge clk) if (!srst_n) qsn <= 4'h2; else qsn <= qsn ^ d;
  always_ff @(posedge clk or posedge arst) if (arst) qa <= 4'h3; else qa <= qa + d;
  always_ff @(posedge clk or negedge arst_n) if (~arst_n) qan <= 4'h4; else qan <= qan - d;
endmodule
