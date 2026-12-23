# Security & Integrity Policy

**aquarius lab, merlin numa**

## Cryptographic Scope

**Important:** `hyperfactor-ipr` and `libsoftdeck` are **combinatorial addressing, priority-weighted sampling, and systems-optimization engines**, **not** general-purpose cryptographic libraries.

- The Feistel permutations (`sd_deck64`, `sd_deck128`, `sd_deck_ml`, `hf_biject_multilimb_*`) use 6-round ARX/SplitMix64 round functions designed for high-throughput, zero-duplicate, bit-exact bijectivity across CPUs, GPUs, and webassembly. They are **not** substitutes for AES, ChaCha20, or SHA-3 in adversarial cryptographic protocols.
- The `hwm1` checkpoint frames combine keyed ARX `MAC32` and `SipARX-64` for fast **fail-closed corruption and tamper detection** (`128/128` 1-bit tamper refusal) on checkpoints and gpu/cpu/cluster seams. For untrusted public-network authentication, wrap frames inside TLS or standard AEAD (AES-GCM / ChaCha20-Poly1305).

## Reporting Issues

If you discover:
- a bijectivity collision, inverse mismatch, or out-of-bounds memory access in any c11, cuda, python, or webassembly target,
- a bypass of fail-closed `hwm1` header/MAC validation, or
- an unsound assumption in any lean 4 proof,

please contact the **aquarius lab, merlin numa** maintainers with a minimal reproducing command or seed.
