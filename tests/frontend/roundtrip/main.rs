//! Reads one FIR file into `Unit` and writes it back to stdout.
#[allow(dead_code)]
#[path = "../../../src/ir/mod.rs"]
mod ir;

fn main() {
    let path = std::env::args().nth(1).expect("usage: fir-roundtrip FILE");
    let text = std::fs::read_to_string(path).expect("readable file");
    let unit: ir::Unit = serde_json::from_str(&text).expect("valid FIR");
    assert_eq!(unit.fir_version, ir::FIR_VERSION);
    println!("{}", serde_json::to_string(&unit).unwrap());
}
