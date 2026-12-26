module pr_sub (
  input  logic [7:0] x,
  input  logic signed [7:0] sx,
  output logic [7:0] ox, osx,
  output logic signed [3:0] so
);
  assign ox  = x;
  assign osx = sx;
  assign so  = x[3:0];
endmodule
module port_resize (
  input  logic signed [3:0] s,
  input  logic [3:0] u,
  input  logic [11:0] w,
  output logic [7:0] s_into_u, u_into_s, w_cut,
  output logic [7:0] ext_out,
  output logic [2:0] cut_out,
  output logic [7:0] part_into_s, sum_in
);
  logic [7:0] n0, n1, n2, n3;
  logic signed [3:0] n4;
  pr_sub a (.x(s), .sx(u), .ox(s_into_u), .osx(u_into_s), .so(ext_out));
  pr_sub b (.x(w), .sx(s[3:0]), .ox(w_cut), .osx(part_into_s), .so(n4));
  pr_sub c (.x(u + s), .sx(w[11:4]), .ox(sum_in), .osx(cut_out), .so());
endmodule
