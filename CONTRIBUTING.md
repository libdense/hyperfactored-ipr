# Contributing to HyperFactored-IPR

**Aquarius Lab, Merlin Numa**

Thank you for your interest in contributing to **HyperFactored-IPR**. This codebase enforces strict deterministic, memory-bounded, and formally verified engineering standards across C11, CUDA, WebAssembly, Python, and Lean 4.

## Engineering Standards

1. **Strict Compiler & Sanitizer Cleanliness:** All C11 code must compile cleanly under both `gcc` and `clang` with `-O3 -std=c11 -Wall -Wextra -Werror -ffp-contract=off` and pass `-fsanitize=address,undefined`.
2. **Cache-Resident, Allocation-Free Hot Loops:**
   - No `malloc`/`calloc`/`free`/`cudaMalloc` inside compute loops.
   - Keep L1d-resident state structures strictly `<= 16,384 B` (verified with `_Static_assert`).
   - Use exact 1-subtract Barrett multiply-high (`barrett_mod` / `barrett_divmod`) instead of hardware 64-bit `/` or `%` on hot paths.
   - Avoid static lookup tables and C++ STL headers in `.cu` kernels.
3. **Zero CUDA Stack Frames & Turing Portability:** Every CUDA kernel must compile with `--fmad=false`, report `0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads` via `nvcc -Xptxas -v`, and emit `0` `LDGSTS` instructions on `sm_75`.
4. **Formal Verification (`lean/`):**
   - Changes affecting bijective addressing, XOR rewind, orthogonal null-space projection, or monotonicity invariants must keep all Lean 4 proofs compiling cleanly with `lean -DwarningAsError=true`.
   - `0 sorry`, `0` custom axioms, and `0 native_decide` are strictly required.
5. **Reproducible Benchmarks:**
   - All performance claims must originate from live compiled runs with exact evaluation conservation and `0 B` hot disk writes.

## Running Verification Locally

```bash
make test
python3 -B -O scripts/verify_all.py
```
