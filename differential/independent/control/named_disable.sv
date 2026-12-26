module named_disable (
  input  wire [7:0] req,
  input  wire [2:0] skip,
  output reg  [2:0] idx,
  output reg  any,
  output reg  [3:0] visited
);
  integer i;
  always @* begin
    idx = 0; any = 0; visited = 0;
    begin : search
      for (i = 0; i < 8; i = i + 1) begin : body
        if (i == skip) disable body;
        visited = visited + 1;
        if (req[i]) begin
          idx = i;
          any = 1;
          disable search;
        end
      end
    end
    if (!any) idx = 3'd7;
  end
endmodule
