#![allow(dead_code)]
#[path = "upstream/lib/examples/ex_alu.rs"]
mod alu;
#[path = "upstream/lib/examples/ex_cheat.rs"]
mod cheat;
#[path = "upstream/lib/examples/ex_blinky.rs"]
mod blinky;
#[path = "upstream/lib/examples/ex_arith.rs"]
mod arith;
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let name = args[1].as_str();
    let unit = match name {
        "alu" => alu::Alu::lowered(name),
        "counter" => cheat::Counter::lowered(name),
        "blinky" => blinky::Blinky::<blinky::Board>::lowered(name),
        "arith" => arith::Arith::lowered(name),
        _ => panic!(),
    };
    let model = match args[2].as_str() {
        "native" => txhdl::netlist::lean::lean(&unit),
        "rtl" => unit.verilog(),
        _ => panic!(),
    };
    std::fs::write(&args[3], model).unwrap();
}
