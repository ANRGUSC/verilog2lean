// One pipeline stage with an AXI-Stream input and output.
module stage #(parameter KEEP = 1) (
  input clk, input rst,
  input s_axis_tvalid, output s_axis_tready, input [7:0] s_axis_tdata, input s_axis_tlast,
  output reg m_axis_tvalid, input m_axis_tready, output reg [7:0] m_axis_tdata, output reg m_axis_tlast);
  // With KEEP = 0 a new word overwrites one that still waits.
  assign s_axis_tready = !m_axis_tvalid || m_axis_tready || !KEEP;
  always @(posedge clk)
    if (rst) m_axis_tvalid <= 0;
    else if (s_axis_tready) begin
      m_axis_tvalid <= s_axis_tvalid || (!KEEP && m_axis_tvalid && !m_axis_tready);
      if (s_axis_tvalid) begin m_axis_tdata <= s_axis_tdata; m_axis_tlast <= s_axis_tlast; end
    end
endmodule
