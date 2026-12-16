# A C++ Clang frontend process feeding a Rust engine through FIR files

C++ is used only for a thin Clang LibTooling frontend that lowers source to FIR (JSON files), and Rust for everything after it. LibTooling is the only complete route to Clang's CFG, but every file touching its headers costs about 1 GB of RAM and long rebuilds. A process boundary confines that cost and gives other languages a seam: a frontend is any program that writes FIR.

## Considered Options

- **All C++**: single language, but slow memory-hungry builds and an engine coupled to Clang types.
- **Python with libclang**: quick to start, but libclang exposes no CFG and whole-program analysis would be slow.
- **Analysing LLVM IR**: gives real dataflow, but loses macros, field names, `== -1` style tests and source-level intent, which is where assumptions live.
