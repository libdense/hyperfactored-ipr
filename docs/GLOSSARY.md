# Plain-English Glossary

**Aquarius Lab, Merlin Numa**

This glossary maps every specialized architectural term in **HyperFactored-IPR** to standard computer science and systems concepts.

| Term | Plain-English Meaning | Where Used |
| :--- | :--- | :--- |
| **Bijective Addressing** | A one-to-one, invertible mapping between a linear counter `0, 1, 2, ...` and an arbitrarily large coordinate space. Guarantees **0 duplicates** and **0 visited hash tables**, with an $O(1)$ inverse `index_of()`. | `softdeck.h`, `hyperfactored_ipr.h` |
| **IPR (Iterative Progressive Refinement)** | Exploring a large space in progressive rounds: start coarse, measure real feedback, refine priority weights or sub-box bounds, commit strictly better deltas, and unwind regressions bit-for-bit. | `sd_warp_ipr_step`, `hyperfactored_ipr.h` |
| **Zero-Cost IPR Branching** | Evaluating dozens or millions of competing search branches over **one shared read-only base slab (`N4`)** using tiny `<= 272 B` sparse delta overlays (`N2`), instead of copying the base state per branch. | `SdWarpBaseN4` + `SdWarpDeltaN2`, `HfSparseWindow16` |
| **`N2` (Virtual Sub-Cavity)** | A lightweight, zero-copy overlay (`<= 272 B`) that mutates a small subset of limbs or priority quotas on top of an immutable `N4` base slab. | `SdWarpDeltaN2`, `SdDeckMLZoomN2` |
| **`N3a` (Vacuum Computation Skipping)** | A 2-bit ternary state (`0 = VACUUM`, `1 = ACTIVE`, `2 = CERTIFIED/EXHAUSTED`, `3 = QUARANTINE`). Vacuum entries are skipped via `ctz` bit-walking so untouched limbs, empty buckets, clean modules, or quiet frames burn **0 FLOPs**. | `SdTritPlane64`, `r7_builder_heal_all`, `r8_apply_code_frontend` |
| **`N3b` (Reversible Differential Lattice)** | A reversible neighbor-stepping structure, such as mixed-radix reflected Gray-code stepping (`O(1)` single-limb mutation) or invertible `RevAct` coupling layers (`O(1)` memory backpropagation). | `sd_n3b_gray_step`, `r8_revact_fwd`/`inv` |
| **`N4` (Immutable Master Slab)** | A single shared, cache- or VRAM-resident read-only state buffer (`4 KiB`, `128 KiB`, `12.5 MiB`, or `119.2 MiB`) read concurrently by all workers at `0 B` per-worker copy cost. | `SdWarpBaseN4`, `HfMasterSlab128K` |
| **`N5` (Involutory XOR WAL)** | A compact write-ahead log (`<= 128 B`) storing `old ^ new`. Applying it once commits; applying it again restores the original `128 KiB–119.2 MiB` state bit-identically (`memcmp == 0`) because `A ^ B ^ B == A`. | `SdN5Cavity`, `HfR7N5WalCavity` |
| **`N6` (Algebraic Canonicalization)** | Exploiting exact mathematical structure before searching, such as smooth prime-power factoring ($2^a 3^b 5^c 7^d$) to eliminate cycle-walking retries, or Lehmer symmetry quotienting. | `sd_n6_smooth_balanced_factor`, `hf_lehmer_rank` |
| **`HWM1` (Authenticated Wire Frame)** | A compact, versioned, little-endian binary frame with fail-closed validation (`magic`, `kind`, `version`, keyed ARX `MAC32`, `SipARX-64`). Any 1-bit flip is rejected before touching destination memory. | `sd_hwm1_*`, `r7_hwm1_*`, `r8_hwm1_*` |
| **`Pass-H` Integrity** | Three-part lightweight integrity suite: (1) keyed ARX `MAC32`, (2) 26-bit standalone inline integrity tag, and (3) `{1,1,1,1}` (`0x0001000100010001ULL`) self-inverse vacuum involution. | `sd_passh_*`, `r7_passh_*` |
| **Dirty-Cone Memoization** | Caching each module's output `MAC32` digest in a dependency DAG. When module `m` changes, downstream modules stop re-executing as soon as their output digest matches the cached value. | `r7_builder_heal_all` |
| **Adversarial Builder × Breaker** | Co-evolutionary verification: a `Breaker` fleet hunts failing boundary and Byzantine witnesses while a `Builder` fleet synthesizes verified, zero-regression patches against all witnesses. | `hyperfactored_selfheal_r7.h` |
| **Brent Cycle Guard** | A 6-entry hash ring preventing iterative refinement or patching from oscillating in short cycles (e.g., fix A → break B → revert A). | `brent_ring[6]` |
| **`RevAct`** | Reversible additive coupling layers (`y1 = x1 + F(x2)`, `y2 = x2 + G(y1)`) whose exact integer inverse reconstructs hidden activations on the fly during analytical backpropagation (`0 B` activation tape). | `r8_revact_fwd`/`inv` |
| **Orthogonal Null-Space Projection** | Projecting an analytical weight gradient orthogonally to protected prior-task directions (`dot(g_perp, u) == 0`), preventing catastrophic forgetting. | `r8_sc049_project_exact` |
| **Roofline Discipline** | Keeping active hot structs strictly inside L1d (`<= 16 KiB`), active tiles inside L2 (`<= 1–2 MiB < 4 MiB`), VRAM under coexistence caps (`< 160 MiB`), and GPU kernels at `0 B` local stack/spills. | `_Static_assert`, `ptxas -v` |
| **Entropy Collapse Budget Law** | Conservation law stating that search over $M$ states only outperforms brute force by the exact bits of genuine structure ($\Delta H_{\text{sym}} + \Delta H_{\text{decomp}} + \Delta H_{\text{warp}} + \dots$) present in the objective. | `README.md`, `DESIGN_EVOLUTION.md` |
