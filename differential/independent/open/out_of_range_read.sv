module out_of_range_read (
  input  logic [5:0] v,
  input  logic [2:0] i,
  output logic b,
  output logic [3:0] p,
  output logic [1:0] w
);
  logic [1:0] arr [0:2];
  assign arr[0] = v[1:0];
  assign arr[1] = v[3:2];
  assign arr[2] = v[5:4];
  assign b = v[i];
  assign p = v[i +: 4];
  assign w = arr[i[1:0]];
endmodule
