# Security & Integrity Policy

**Aquarius Lab, Merlin Numa**

## Cryptographic Scope

**Important:** `HyperFactored-IPR` and `libsoftdeck` are **combinatorial addressing, priority-weighted sampling, and systems-optimization engines**, **not** general-purpose cryptographic libraries.

- The Feistel permutations (`sd_deck64`, `sd_deck128`, `sd_deck_ml`, `hf_biject_multilimb_*`) use 6-round ARX/SplitMix64 round functions designed for high-throughput, zero-duplicate, bit-exact bijectivity across CPUs, GPUs, and WebAssembly. They are **not** substitutes for AES, ChaCha20, or SHA-3 in adversarial cryptographic protocols.
- The `HWM1` checkpoint frames combine keyed ARX `MAC32` and `SipARX-64` for fast **fail-closed corruption and tamper detection** (`128/128` 1-bit tamper refusal) on checkpoints and GPU/CPU/cluster seams. For untrusted public-network authentication, wrap frames inside TLS or standard AEAD (AES-GCM / ChaCha20-Poly1305).

## Reporting Issues

If you discover:
- a bijectivity collision, inverse mismatch, or out-of-bounds memory access in any C11, CUDA, Python, or WebAssembly target,
- a bypass of fail-closed `HWM1` header/MAC validation, or
- an unsound assumption in any Lean 4 proof,

please contact the **Aquarius Lab, Merlin Numa** maintainers with a minimal reproducing command or seed.
