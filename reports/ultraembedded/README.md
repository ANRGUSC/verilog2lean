# Test benches for two reports

Each test bench runs on the unchanged source of the project, prints `FAIL` if the problem is there, and names the
commit that it was tested with. The first lines of each file say how to run it.

| Test bench | Design | Problem |
|---|---|---|
| [dcache_axi_tb.v](dcache_axi_tb.v) | [biRISC-V](https://github.com/ultraembedded/biriscv) `dcache_axi` | A write address is lost if the slave accepts the data first. |
| [usbf_fifo_tb.v](usbf_fifo_tb.v) | [USB device](https://github.com/ultraembedded/cores/tree/master/usb_device) `usbf_fifo` | A push or pop in the cycle of a flush keeps old bytes in the FIFO. |

The [interface checks](../../docs/interfaces.md) of verilog2lean found both.
