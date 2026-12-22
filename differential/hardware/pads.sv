// Two bidirectional pads, one with two internal drivers, and a tri-state output.
module pads(input wire oe, sel, input wire [2:0] d, inout wire [2:0] bus,
            inout wire line, output wire [2:0] seen, output wire heard, output wire z);
    assign bus = oe ? d : 3'bzzz;
    assign seen = bus;
    assign line = oe ? d[0] : 1'bz;
    assign line = (sel & !oe) ? d[1] : 1'bz;
    assign heard = line;
    assign z = sel ? d[2] : 1'bz;
endmodule
