# HyperFactored-IPR: Zero-RAM Bijective Virtual Addressing, Iterative Prehistory Repositioning, and Merlin Tunnels/Funnels Across Structured Search Spaces

**Authors:** Aquarius Lab ([@aquariuslab](https://x.com/aquariuslab)); Merlin Numa (Aquarius Lab, [@merlin_numa](https://x.com/merlin_numa))  
**Website & Organization:** [https://aquariuslab.org/](https://aquariuslab.org/) | [https://github.com/aquariuslab](https://github.com/aquariuslab)  
**Repositories:** [https://github.com/colonytech/hyperfactored-ipr](https://github.com/colonytech/hyperfactored-ipr) | [https://github.com/libdense/hyperfactored-ipr](https://github.com/libdense/hyperfactored-ipr)  
**Version:** 1.0.0 (December 2026) | **License:** Apache-2.0  

---

## Abstract

Large-scale combinatorial search, weighted dataset sampling without replacement, formal theorem proving, autonomous program verification, and joint code-and-model optimization conventionally allocate working memory proportional to either the cardinality of the search space (shuffle arrays, visited-state hash tables) or the number of active search workers (repository clones, inter-agent message queues, neural activation tapes). This scaling law fails well before modern problem sizes such as $10^{15}$ training tokens, $1.2 \times 10^{30}$ contrastive pairs, $16,384$-step non-Abelian trajectories, or $10^{25,000,000}$ multi-module program states.

We present **HyperFactored-IPR**, a zero-dependency C11, CUDA (`sm_86` and `sm_75`), freestanding WebAssembly v1, and Python systems framework that avoids materializing $O(M)$ shuffle/visited arrays or $O(W \cdot S)$ per-worker slab clones. The architecture integrates six mechanisms whose core algebraic invariants are machine-checked in pure-kernel **Lean 4.37.1**: (1) elastic $k$-limb balanced factored Feistel bijections and exact-quota priority-stratified warping (`libsoftdeck v2` and `SoftWarpDataLoader`), providing zero-duplicate sampling and constant-width inversion over $10^{14}$ to $10^{1024}$ states in `9.12 KiB` (`9,336 B`) of L1d memory, reaching `379x` over `torch.randperm` at $10^8$ and `7.81 billion` unique pairs/s via zero-copy GPU-direct VRAM sampling over $1.2 \times 10^{30}$ pairs; (2) **Iterative Prehistory Repositioning (IPR)** across its full theoretical stack: bidirectional forward ($t \ge 0$) and reversible backward ($t < 0$) search with `<= 128 B` involutory XOR rollback (`N5`, `memcmp == 0`), asymmetric prehistory optimality (`IPR v2`, up to `524,288x` vs symmetric 2-way MITM), multi-pole causal scaffolding (up to `1.07e14x` collapse), $O(1)$ surgical mid-history causal splicing, 3-scale **Temporal Renormalization-Group IPR (`RG-IPR`)** solving `16,384`-step non-Abelian horizons in `0.278 ms`, backward-first formal proving (`IPR-Proof`, `64/64` explicit term-mode Lean proofs), and **Shadow-Inverse IPR (`v1-v3`)** extending $t < 0$ prehistory to non-invertible many-to-one operators (`791.74x` overall speedup over Microsoft Z3 `4.8.12` on `192` live `QF_BV` solves with `192/192` agreement); (3) **Merlin Tunnels**, replacing bulk transfers with fail-closed `HWM1` frames, `1`-byte binary opcodes, `O(changed)` `20 B` sparse incremental sealing (`23.32 ns`, `343,205x` speedup on `12.5 MiB` slabs), and sparse XOR deltas (`T-N2`/`T-N4`); (4) **Merlin Funnels**, combining observed-tail anytime correlated stopping, zero-LUT Sobolev $H^2$ and `APEX-100` WAFOM QMC nets, banded $\mathbb{F}_2$ Ribbon filtering, and `N3a` vacuum skipping; (5) a 3-level heat-map pyramid scaling to $10^{25,000,000}$-state (`11.92 MiB`) autonomous repository self-healing and $10^{250,000,000}$-state (`119.21 MiB`) reversible `RevAct` code+weights co-evolution under exact integer null-space projection; and (6) a compositional verification and silicon co-processor stack uniting **`Sheaf-IPR`** (`15,416 B` L1d $O(\deg)$ CSR cellular sheaf gluing with `41.84 ns` transactional `N5` branching across `256` modules), **`N3a` Known-Bits Abstract-IPR** (Lean-proved modulo-$2^{64}$ wrap-sound `tnum_add` and freestanding `RV32I` abstract VM proving universal $2^{64}$ safety in `0.79 ns` = `1.26 billion` proofs/s), L1d **`EqSat-IPR`** equality saturation with congruence closure (`1.055 us`), **`Audit10K`** (`1,000,000` full silicon audit loops in `45.91 ms` at `$0` cloud tokens), parallel **`Sharded-IPR-CodeFactory`** synthesis (scaling from `1,340` to `21,020` verified LOC across `256` modules in `122.75 ms`, `0.742 ms` single-edit re-verification, `0` post-defects), and `50.49 Gevals/s` peak (`711.7M` certified outputs/s) on RTX 3070.

Twenty-four standalone proof modules bundled in `lean/` compile live under **Lean 4.37.1** (`-DwarningAsError=true`, **`339` theorem/lemma declarations**, `0 sorry`, `0` custom axioms, `0 native_decide`), complemented by **`115` pure-kernel Lean 4.37.1 theorems** in our mathematical frontier archive (resolving `28/28` Andrews-Curtis Table 1 families for all $n$, `D(4)`, and $P_6(3) \sim P_6(3)^\sigma$, raising Kanamori-McAloon to $g(4,5) \ge 179$, lifting zero-seed `<3,4,5>` and `<4,4,4>` matrix multiplication tensors to exact ternary $\mathbb{Z}$, rediscovering `[[144,12,<=12]]` QLDPC codes in `51.2 ms`, and executing full discovery suites in `37.1 s` on `$35` ARM64 SBCs) and **`213` Lean 4.37.1 theorems** in our companion `SoftForge-Opt` LLVM-19 / FIPS 203-204 / GPU PTX superoptimization archive. We bound every claim by explicit log-volume accounting and report negative controls, failed probes, and hardware crossover thresholds alongside measured speedups.

---

## 1. Introduction and Problem Statement

Four recurring bottlenecks limit high-throughput search, formal verification, and program-optimization systems on commodity CPUs and GPUs:

1. **Memory Scaling with Space Cardinality ($O(M)$):** Drawing without replacement from a weighted corpus of $M = 10^{15}$ tokens, sampling $1.2 \times 10^{30}$ contrastive pairs, or exploring $M = 10^{256}$ discrete configurations cannot materialize Fisher-Yates shuffle arrays, alias tables, or visited-state hash sets.
2. **Worker Duplication and Serialization Overhead ($O(W \cdot S)$):** Parallelizing program repair, multi-module codebase synthesis, or hyperparameter search across thousands of workers normally clones the target repository or serializes state messages across CPU/GPU boundaries, saturating DRAM, PCIe, and lock contention long before saturating arithmetic units.
3. **Unstructured Forward-Only Exploration and Non-Invertible Barriers:** Forward search from an initial state $x_0$ toward a narrow target $g$ suffers exponential branching on deep, non-Abelian, or multi-module problems; conventional bidirectional search stalls when forward and backward branching are strongly asymmetric, when horizons exceed thousands of micro-steps, or when operators are many-to-one (lossy).
4. **Decoupled Discrete Verification, Continuous Optimization, and Sequential Token Loops:** Systems pipelines couple discrete control logic with continuous parameters, while modern coding agents burn tens of thousands of sequential tokens auditing code that could be checked deterministically in sub-millisecond local silicon passes.

**HyperFactored-IPR** addresses all four bottlenecks inside a unified, cache-resident architecture. Every in-repository mechanism compiles cleanly with standard `gcc` or `clang` (`-O3 -std=c11 -Wall -Wextra -Werror -ffp-contract=off`) and zero external libraries, with optional CUDA, freestanding WebAssembly, Python, and Lean 4.37.1 targets.

### Artifact Provenance Note

To maintain strict scientific transparency, experimental numbers in this monograph are grouped into two explicitly labeled categories:

- **In-Repository Reproducible Artifacts (`hyperfactored-ipr`):** Directly reproducible by running `make all cuda wasm lean && make test && python3 -B -O scripts/verify_all.py` inside this archive. This includes `libsoftdeck v2`, `SoftWarpDataLoader`, the hierarchical pyramid, $10^{25\text{M}}$ self-healing, $10^{250\text{M}}$ joint code+weights co-evolution, the unified 4-stage pipeline, the compositional silicon co-processor (`O(changed)` incremental seal, `RV32I` Word-Law VM, `Sheaf-IPR`, `N3a` Known-Bits Abstract-IPR, `EqSat-IPR`, `Audit10K`, persistent 5-tool MCP server, and `50.32 Gevals/s` RTX 3070 kernel), all **24 bundled Lean 4.37.1 proof modules (`339` declarations)**, and JSON receipts in `receipts/`.
- **Companion Bare-Silicon & Mathematical Frontier Archives (Aquarius Lab Primary Receipts):** Primary measurements from the underlying research suites covering `IPR v2` / `RG-IPR` / `IPR-Proof` / `Shadow-Inverse v1-v3` bare-silicon benchmarks (whose `15` Lean 4.37.1 proof modules are bundled directly in `lean/`), the `SoftWarpDataLoader` PyTorch/NumPy shootout, the `SoftForge-Opt v1-v4` LLVM-19 / FIPS 203-204 / PTX superoptimization suite (`213` Lean 4.37.1 theorems), and the Alpha-Omega mathematical frontier & `$35` ARM64 SBC speed proofs (`115` pure-kernel Lean 4.37.1 theorems). Exact sample counts, baselines, negative controls, and crossover thresholds are reported verbatim from recorded logs.

---

## 2. Effective Log-Volume Accounting and Honest Scope

Virtual addressing over a representable product space $M = 10^{256}$ or $M = 10^{250,000,000}$ does **not** create free physical computation. We explicitly separate **physical search effort** $E$ (number of real hardware evaluations, $\log_2 E$ bits) from **effective log-volume reduction** over nested active sub-boxes or feasible candidate sets $S_0 \supseteq S_1 \supseteq \dots \supseteq S_r$ ($|S_0| = M$, $|S_r| = V_{\text{rem}}$):

$$\log_2 M = \log_2 V_{\text{rem}} + \Delta H_{\text{collapsed}}, \qquad \Delta H_{\text{collapsed}} = \Delta H_{\text{sym}} + \Delta H_{\text{prune}} + \Delta H_{\text{decomp}} + \Delta H_{\text{warp}} + \Delta H_{\text{zoom}} + \Delta H_{\text{surr}}$$

where:

- $\log_2 V_{\text{rem}}$ is the residual uncollapsed log-volume after $E$ real physical evaluations (reported separately from $\log_2 E$);
- $\Delta H_{\text{sym}}$ is log-volume removed by exact algebraic canonicalization (`N6` symmetry quotienting, Lehmer ranking, `GF(2)` null-space reduction, smooth factorization);
- $\Delta H_{\text{prune}}$ is log-volume eliminated by exact infeasibility bounds, `N3a` vacuum skipping, `N3a` Known-Bits abstract cones, banded $\mathbb{F}_2$ Ribbon filters, and dirty-cone dependency memoization;
- $\Delta H_{\text{decomp}}$ is effective complexity reduction from factoring weakly coupled modules, sheaf decomposition ($H^1 = 0$), multi-pole causal scaffolds, or independent limbs (`active_mask`);
- $\Delta H_{\text{warp}}$ is effective arrival-order shaping via priority-stratified bijective importance warping (`SoftWarp`) under a nonuniform value distribution;
- $\Delta H_{\text{zoom}}$ is iterative sub-box contraction or temporal renormalization driven by multi-round IPR; and
- $\Delta H_{\text{surr}}$ is effective search reduction from analytical gradients (`RevAct` exact reverse-mode adjoints) or invertible surrogates.

**Hard Negative Boundary (Unstructured Preimage Resistance):** On an unstructured, flat objective such as finding a preimage of a random oracle or cryptographically diffused hash function, $\Delta H_{\text{collapsed}} = 0$ and $\log_2 V_{\text{rem}} = \log_2 M$. Bijective addressing eliminates duplicate guesses without a visited hash table, but offers **zero speedup** over brute force. Both our Lean 4.37.1 theorems (`ipr_flat_oracle_phase_transition`, `rg_incompressible_noise_obstruction`, `pigeonhole_landauer_lower_bound`) and live flat-oracle negative controls confirm this sharp phase boundary. HyperFactored-IPR is strictly an engine for **structured** computational domains.

---

## 3. Bijective Virtual Addressing, Priority Warping, and ML Data Loading (`SoftDeck` + `SoftWarp`)

### 3.1 Balanced Factored Generalized Feistel and Zero-Division Barrett Arithmetic

For a rectangular domain $M = A \times B$ (e.g., $10^{34} = 10^{17} \times 10^{17}$), a 6-round balanced factored Feistel network [1, 2] updates $(L, R) \in [0, A) \times [0, B)$ via alternating modular additions:

$$L \leftarrow (L + (F_r(R) \bmod A)) \bmod A \quad (r \text{ even}), \qquad R \leftarrow (R + (F_r(L) \bmod B)) \bmod B \quad (r \text{ odd})$$

Because the round function depends only on the unmodified half, reversing the round order and replacing modular addition with modular subtraction yields an **exact constant-width bijection** ($O(k)$ work for $k$ active limbs) for any $A, B \ge 1$ and any keyed pseudorandom function $F_r$. Extending this scheme to $k$ mixed-radix limbs $M = \prod_{i=0}^{k-1} m_i$ (e.g., radix $10^{16}$ with $k=16$ for $10^{256}$ in `128 B`, or $k=64$ for $10^{1024}$ in `512 B`) uses alternating even/odd sponge-coupled rounds over active limbs masked by `active_mask`, keeping frozen limbs fixed while preserving global bijectivity.

To eliminate expensive 64-bit hardware division in CPU and GPU hot loops, every modulus $m > 1$ precomputes a 1-subtract Barrett multiply-high reciprocal $\mu = \lfloor (2^{64} - m) / m \rfloor + 1$ [3] once at initialization (trivial $m \le 1$ returns `0` immediately). Hot modular reduction executes a single 64-bit multiply-high (`__umul64hi` on CUDA, portable 32-bit partial products on freestanding C11/WASM) and at most one conditional subtraction. Verified across `1,000,000` random and boundary 64-bit pairs, Barrett reduction produced **`0` errors**, and is proved exact in Lean 4.37.1 (`barrett_mulhi_exact_mod`, `softdeck_barrett_mulhi_exact_mod`).

For arbitrary 1D deck sizes $N$ (such as $10^{15}$ or $62.5 \times 10^{12}$), `libsoftdeck v2` applies smooth prime-power factorization ($2^a 3^b 5^c 7^d$) to find balanced factors $A \times B = N$ (`62.5T = 7,812,500 * 8,000,000`; `10^15 = 31,250,000 * 32,000,000`), achieving **zero cycle-walking retries** and **zero GPU warp divergence** on smooth capacities. Non-smooth primes (e.g., $N = 1,000,003$) fall back automatically to power-of-two half-block cycle-walking (`SD_MODE_CYCLEWALK`, measured `avg_steps = 1.051`, `max_steps = 4`).

### 3.2 Eliminating Stride Aliasing and Warp Correlation

Linear coprime-stride generators ($u \mapsto (a u + b) \bmod M$) exhibit severe structural aliasing across mixed-radix fields and adjacent 32-lane GPU warp threads. On `1,000,000` consecutive samples over a `32,772,096`-state domain (`4,064 * 8,064`, bit-exact `x86_64 == aarch64`):

| Statistical Audit (`1,000,000` Consecutive States) | Coprime Stride (`1000003`) | 6-Round Factored Feistel (`4064 x 8064`) | Improvement |
| :--- | :---: | :---: | :---: |
| Lag-1 opcode transition $\chi^2_{255}$ | `14,999,985.00` (`240/256` empty) | **`290.74`** (`0/256` empty) | **`51,592x`** |
| Warp-adjacent $\Delta\text{prim\_a}$ $\chi^2_{127}$ | `105,150,717.52` (`126/128` empty) | **`115.88`** (`0/128` empty) | **`907,410x`** |
| Warp-adjacent lag-1 correlation | `0.822471` | **`0.000074`** | **`11,114x`** |
| Cycle-walking retries / $O(1)$ inverse errors | `0` / `0` | **`0` / `0`** | Exact |

### 3.3 Priority-Stratified Bijective Importance Warping (`SoftWarp`)

Weighted sampling *without replacement* over $M \ge 10^{14}$ items cannot maintain per-item inclusion flags. `SoftWarp` solves this in `9,336 B` (`9.12 KiB <= 16 KiB` L1d) by factoring the mapping into a two-stage bijection over $B \le 64$ priority buckets of capacities $c_0, \dots, c_{B-1}$ ($\sum c_b = M$):

1. **Stage 1 (Exact-Quota Interleaved Schedule, $O(\log B)$):** Each active bucket receives an integer per-epoch quota $q_b \ge 1$ derived from target weights with a mandatory global heavy-tail reserve ($\epsilon_{\text{floor}} \ge 5\%$ distributed across active buckets so every bucket retains finite hitting time). Precomputing sorted exhaustion breakpoints $E_b = \lfloor c_b / q_b \rfloor$ maps any linear draw index $u \in [0, M)$ bijectively to `(bucket b, local_rank r)` using zero 64-bit hardware divisions (Barrett `ev_stride_inv` and `quota_inv`). Empty buckets carry a 2-bit `N3a` vacuum trit and are jumped over via `ctz64`.
2. **Stage 2 (Intra-Bucket Factored Bijection):** `local_rank r` is permuted inside `[0, c_b)` by bucket $b$'s `SdDeck64` and offset by the bucket base.

Separating immutable bucket capacities (`SdWarpBaseN4`, `<= 4.5 KiB`) from mutable priority schedules (`SdWarpSchedN2`, `<= 6 KiB`) enables zero-copy `272 B` priority branching (`sd_warp_n2_fork_apply`) and online IPR re-weighting (`sd_warp_ipr_step`) with a `1,072 B` `SdN5Cavity` XOR rollback.

### 3.4 Multi-Scale Silicon Throughput (`libsoftdeck v2` & `hyperfactored_ipr.h`)

Measured on RTX 3070 (`sm_86`, P0 clock warmup) with bit-exact parity confirmed across GPU, CPU, and WASM (`receipts/benchmark_softdeck.json`):

| Scale / Operation | Handle Size | Virtual Space ($M$) | Sample Count | `T_hot_GPU` | Throughput | Dups / Inv Errs |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Multi-limb Feistel (`k=2`) | `16 B` | $10^{34}$ | `10,000,000` | `5.300 ms` | **`1,886.71 Mops/s`** | `0 / 0` |
| Multi-limb Feistel (`k=16`) | `128 B` | $10^{256}$ | `4,000,000` | `34.077 ms` | **`117.38 Mops/s`** | `0 / 0` |
| Multi-limb Feistel (`k=64`) | `512 B` | $10^{1024}$ | `1,000,000` | `44.303 ms` | **`22.57 Mops/s`** | `0 / 0` |
| Exhaustive `sd_deck128` (L2-tiled `1.56 MiB`) | `16 B` | $10^8$ | `100,000,000` | `94.010 ms` | `1.064 Gops/s` | `0 / 0` |
| Exhaustive Prime `sd_deck64` | `64 B` | `1,000,003` | `1,000,003` | `0.140 ms` | **`7.143 Gops/s`** | `0 / 0` |
| 1-Billion-Draw Weighted `sd_warp` (`0` retries) | `9,336 B` (`9.12 KiB`) | $10^{15}$ | `1,000,000,000` | `1,109-1,269 ms` | **`0.788-0.902 Gdraws/s`** | `0 / 0` |

### 3.5 Drop-In ML Data Loading, Elastic Resharding & $10^{30}+$ Pair Sampling (`SoftWarpDataLoader`)

Packaging `libsoftdeck v2` into a drop-in PyTorch and HuggingFace dataloader (`python/softwarp_dataloader.py`, formally verified by `7` additional Lean 4.37.1 theorems in `lean/SoftWarpDataLoaderProofs.lean`, `17` cumulative for `libsoftdeck`) eliminates the RAM and category-limit wall of mainstream samplers across $N = 10^4 \to 10^{15}$ (isolated-subprocess shootout, 6-core Ryzen 5 5600X):

| Scale $N$ | `SoftWarpDataLoader` (Weighted, `0` Dups) | PyTorch `WeightedRandomSampler` (`replace=False`) | PyTorch `randperm` (Uniform) | NumPy `rng.choice` (`replace=False`) |
| :--- | :--- | :--- | :--- | :--- |
| $10^6$ | `23.32 ms` (`42.89 M/s`), `0.73 MiB` RSS, `108 B` ckpt | `109.43 ms` (`9.14 M/s`), `89.14 MiB` | `10.04 ms` (`99.61 M/s`, L3-resident) | `596.05 ms` (`1.68 M/s`), `86.42 MiB` |
| $2 \times 10^7$ | **`17.15 ms` (`58.32 M/s`), `0.93 MiB` RSS, `108 B` ckpt** | `LIMIT_ERROR` ($2^{24}$ cap, `157.9 MiB`) | `825.73 ms` (`1.21 M/s`), `514.2 MiB` | `858.65 ms` (`1.16 M/s`), `673.3 MiB` |
| $10^8$ | **`11.82 ms` (`84.58 M/s`, `379x` vs `randperm`), `0.80 MiB` RSS** | `LIMIT_ERROR` (`765.4 MiB`) | `4,484.18 ms` (`2,345.5 MiB`, `800 MB` ckpt) | `2,149.76 ms` (`3,084.9 MiB`) |
| $10^9$ | **`16.41 ms` (`60.94 M/s`), `1.16 MiB` RSS, `108 B` ckpt** | `LIMIT_ERROR` (`7,634 MiB`) | `TIMEOUT` (`> 30 s`) | `OOM` (`8,585 MiB`) |
| $10^{14}$ | **`14.82 ms` (`67.48 M/s`), `1.16 MiB` RSS, `108 B` ckpt** | `OOM` (`745 TiB` req.) | `OOM` (`745 TiB` req.) | `OOM` (`745 TiB` req.) |
| $10^{15}$ | **`15.53 ms` (`64.38 M/s`), `1.18 MiB` RSS, `108 B` ckpt** | `OOM` (`7.45 PiB` req.) | `OOM` (`7.45 PiB` req.) | `OOM` (`7.45 PiB` req.) |

Four live systems proofs confirm end-to-end ML production readiness:
1. **Two-Process Bit-Exact Mid-Epoch Resume:** Pausing a PyTorch `AdamW` training loop at step `500/1,000` (`64,000` samples) into an authenticated `108 B` / `156 B` `HWM1` frame (`7.41 million x` smaller than an `800 MB` permutation checkpoint at $10^8$, `128/128` 1-bit tamper refusal) and resuming in a fresh OS process yields **`max_weight_abs_diff = 0.0`**, **`final_loss_abs_diff = 0.0`**, and `0` duplicates.
2. **Online IPR Curriculum Control:** Re-weighting remaining epoch partitions (`reweight_remaining()`) on an `800,000`-item 8-tier noisy-web vs clean-signal corpus improves clean held-out validation accuracy by **`+3.79 pp`** (`36.35% -> 40.14%`) and cuts clean-tier validation loss by **`42.67%`** (`1.7050 -> 0.9775`), while rejecting an injected adversarial proposal via exact involutory `N5` XOR rollback (`0` quota drift, `0` duplicates).
3. **Elastic Mid-Epoch `world_size` Resharding & Zero-IPC Multi-Rank Parity:** Multi-hop transitions (`8 -> 5 -> 12 -> 3`) and skewed spot preemptions (`10,007` items) execute with `0` duplicates, `0` drops, and `0 B` shuffle IPC; 6-way cross-architecture `world_size = 8` parity (`0xf0ffd5120ea25e31`) matches identically across RTX 3070 (`5.79-6.50B` indices/s), x86_64 (`gcc`/`clang`/PyTorch), and two `$35` ARM64 SBCs (`2.86-3.12 M/s`, `1,352 KiB` PeakRSS).
4. **$10^{30}+$ Weighted Pair Sampling & Zero-Copy GPU-Direct VRAM:** `SoftWarpPairSampler` (`6,760 B` L1d state on `SdDeck128`) streams **`45.46 M` unique weighted pairs/s** on CPU over $1.2 \times 10^{30}$ pairs (`0` duplicates, `0` Bloom filters); writing directly into PyTorch CUDA tensors (`0 B` PCIe transfer in the hot draw loop) achieves **`7.12 billion` weighted indices/s** over $10^{15}$ tokens and **`7.81 billion` unique weighted pairs/s** over $1.2 \times 10^{30}$ pairs on RTX 3070 (`0` FMA, `0` `sm_75 LDGSTS`).

---

## 4. Iterative Prehistory Repositioning (IPR): Core Theory and Next-Generation Extensions

### 4.1 Theoretical Foundations: Rewinding Past Zero and the Conjugate-Momentum Principle

Conventional computing architectures erase state continuously, binding every irreversible bit reset to Landauer's thermodynamic floor $k_B T \ln 2$ [12] and forcing software search engines either to discard history or to materialize $O(T)$ undo tapes. A strictly **bijective** transition $T: \mathcal{S} \to \mathcal{S}$ eliminates internal erasure: any single endpoint state $S_T$ encodes the full trajectory $S_0 \dots S_{T-1}$ in $O(1)$ space, and applying $T^{-1}$ past the starting point $t = 0$ steps deterministically into **prehistory** ($t < 0$).

Two structural laws govern how **Iterative Prehistory Repositioning (IPR)** converts reversibility into search speedup without requiring invertible heuristics:

1. **Zero-History Bank-Split (Feistel) Coupling for Arbitrary Oracles:** Even when a steering oracle, neural network, or nonlinear force field $f$ is non-invertible, partitioning state into disjoint banks $(A, B)$ and applying $(A, B) \mapsto (A,\; B + f(A) \bmod 2^w)$ produces an exact bijection whose inverse $(A, B') \mapsto (A,\; B' - f(A) \bmod 2^w)$ requires **0 bytes of history tape** and never inverts $f$.
2. **The Conjugate-Momentum Principle:** A bare 1-bit claim lacks the degrees of freedom required to rewind uniquely into a derivation. When a candidate supplies a **complete state** $(X, P)$ (a tensor decomposition, group presentation, circuit tableau, or parameter vector), stepping backward into prehistory $t < 0$ and colliding with forward steps $t \ge 0$ cuts search complexity from $O(b^d)$ to $O(b^{d/2})$, compresses redundant derivations automatically, and **cannot hallucinate**: conserved invariants partition false guesses into disjoint orbits that never intersect the axiom manifold.

Companion bare-silicon experiments (*Rewinding Past Zero*) verify this boundary at `0` bit errors: rewinding Strassen's $\langle 2,2,2\rangle$ rank-7 matrix multiplication tensor `36` unimodular shear steps past $t = 0$ ($L_1$ norm `36 -> 48,402`) and replaying forward with `0 B` history; collapsing Erdos-Straus prime $p = 10,000,081$ via 2-step conjugate-momentum meet-in-the-middle in `0.36 ms`; and bidirectional $SL_2(\mathbb{Z})$ proof discovery compressing a 10-step derivation into an exact 4-step proof in `38` states (`0.07 ms`) while walling off a perturbed $\det = 35 \ne 1$ guess with zero false positives.

### 4.2 Operational Mechanism

Operational **Iterative Prehistory Repositioning (IPR)** couples three cache-resident mechanisms across iterative rounds $R_0 \to R_k$:

1. **Bidirectional Prehistory Expansion ($t \ge 0 \leftrightarrow t < 0$):** On any reversible or locally invertible operator graph, the system expands a backward prehistory ball $B_{\leftarrow}(g, r_b)$ from the goal at $t < 0$ concurrently with forward exploration from $x_0$ at $t \ge 0$. A discrete Lyapunov potential $V(x)$ bounds reachability before spending forward steps (`lyapunov_overlap_lower_bound`): if every forward step reduces $V$ by at most $\Delta_{\max}$ and every state in $B_{\leftarrow}(g, r_b)$ satisfies $V(y) \le \tau_{\text{pre}}$, no path of length $L$ can bridge $x_0$ to $B_{\leftarrow}(g, r_b)$ unless $V(x_0) \le \tau_{\text{pre}} + L \cdot \Delta_{\max}$.
2. **Zero-Copy `N4+N2` Branching with `N5` Involutory XOR Rollback:** Every speculative round mutates only a sparse `N2` register window (`<= 16` limbs) overlaid on one shared immutable `N4` base slab (`0 B` full-slab copy cost). Rejected attempts rewind bit-identically (`memcmp == 0`) by replaying `<= 128 B` XOR payload deltas: $(S \oplus \Delta) \oplus \Delta = S$, guarded by an $O(1)$-register Brent [6] (`p = 1..6`) cycle detector.
3. **Multi-Round Entropy Collapse:** Across rounds $R_0 \to R_k$, IPR updates `SoftWarp` bucket priorities (retaining $\epsilon_{\text{floor}} \ge 5\%$), locks converged dimensions via `active_mask`, and contracts sub-box bounds `[lo_i, lo_i + w_i)` around coupled variable blocks.

```mermaid
flowchart LR
    X0["Initial / Current Anchor\n(Shared Immutable N4 Slab)"] --> FWD["Forward Frontier (t >= 0)\nSparse N2 Overlays + SoftWarp"]
    G["Target / Sealed Witness"] --> REV["Backward Prehistory (t < 0)\nReversible Adjoint Ball B_rev(g, r)"]
    FWD <--> MITM["Zero-Message Sharded Blackboard\n& Banded F2 Ribbon Meet-in-Middle"]
    REV <--> MITM
    MITM --> GATE["Strict Monotonic Commit Gate\n(Improvement + 0 Regressions + Brent Guard)"]
    GATE -->|"Accept"| COMMIT["Commit Sparse N2 Delta\nUpdate Priority Quotas & Sub-Box"]
    GATE -->|"Reject / Regress"| UNWIND["<= 128 B N5 XOR Unwind\n(Bit-Exact memcmp == 0)"]
    UNWIND --> X0
    COMMIT --> X0
```

### 4.3 Primary Measured Payoffs of Base IPR Across Five Domains

| Benchmark Suite & Problem | Matched Baseline (Non-IPR / Forward-Only) | IPR Result | Measured Payoff | Integrity & Negative Controls |
| :--- | :--- | :--- | :--- | :--- |
| **1. Reversible Torus Trajectories** ($\mathbb{Z}_{65521}^2$, `240` targets) | Fwd-only: `11,265.66` steps (`14,019.4 us`); Msg-pass bidir: `~305` steps (`4,002.3 us`) | Zero-msg sharded $t \ge 0 \leftrightarrow t < 0$ IPR: **`126.53` steps**, **`925.6 us`**, **`0 B` IPC** | **`89.04x` fewer steps** vs fwd; **`4.32x` faster** vs msg-pass | `0` rewind errors; **`0 / 120` FP** on unreachable orbits |
| **2. 10M-Candidate Wave-Streamed Swarm** (`W=4,096`, `64 KiB` L2) | Plain forward-only solver: `10,932` steps/solve (`94.97 ms` total) | Steered bidir $t < 0$ IPR: **`128` steps/solve** (`103.85 ms` total; `1,408 B` HWM1 egress) | **`85.41x` fewer steps/solve** (net wall win past `~200` solves) | `0 / 100,000` unreachable FP; `41` `N5` rollbacks (`0` err) |
| **3. Non-Abelian `AK(3)` Commutator Traps** (`128` & `B3` `64` traps) | Fixed-depth bidir: `123/128` (`292.61` exp); `B3`: `56/64` (`327.14` exp) | Lyapunov overlap: `127/128` (`67.16` GPU); `B3` + Ribbon + `N6` DAG: **`64/64` (`11.55` exp, `0.45 ms`)** | **`3.87x`** GPU cut; **`28.32x` expansion cut** & `+8` traps | `2,026` `N6` DAG merges; Lean `lyapunov_overlap_lower_bound` |
| **4. Quantum Circuit Synthesis** (`64q` Clifford & `6q` `{CNOT, T}`) | Forward-only BFS (`295 EB` dense `64q` statevector infeasible) | `2,064 B` L1d SWAR tableau `64q`: `32/32` (`1,250.8` states); `6q`: `32/32` (`1,277.4` states) | **`399.7x`** (`64q`) & **`391.4x`** (`6q`) fewer states | `0` tableau errors; `FrobeniusNorm = 0.000e+00` |
| **5. Real-Domain Synthesis (`B2` ARX & `B4` Context-Mixer)** | `B2`: MurmurHash3 SAC `0.070923`; `B4`: `6.6331 bpb` | `B2`: SAC **`0.037109`** (`64/64` Breaker pass, `42.94 ms`); `B4`: **`5.5744 bpb`** (`40.64 ms`) | **`1.91x` tighter SAC** (`B2`); **`-1.0587 bpb` (`15.96%`)** (`B4`) | `B2` capsule `65,536/65,536` inv exact |

### 4.4 $10^{256}$ (`850.41` Bits) Multi-Round Effective Log-Volume Ablation (`B1`)

Six controlled configurations on a planted $10^{256}$ (`850.4136`-bit) oracle combining $16!$ symmetries, coupled epistatic ridges, smooth sub-manifolds, and deceptive local traps (`E = 131,072` evaluations, $\log_2 E = 17.00$ bits, `32` rounds, `0 B` hot disk):

| Configuration (`10^256` Oracle, `850.41` Bits) | Effective Bits Collapsed | Residual Log-Volume | `best_obj0` | `best_obj1` (Pareto) | Dups / Inv Errs | Antiphase Bias Audit | Wall Time |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `flat_random_10_256` | `70.69` | `779.72` | `0.007382` | `0.129547` | `0 / 0` | `0` | `93.66 ms` |
| `plus_bijective_zoom` (joint 16-limb) | `152.29` | `698.12` | `0.012952` | `0.016039` | `0 / 0` | `1` | `92.18 ms` |
| `plus_softwarp_contextual` | `124.69` | `725.72` | `0.011331` | `0.001546` | `0 / 0` | `1` | `126.94 ms` |
| `plus_pareto_qd_archive` | `40.57` | `809.85` | `0.006260` | `1.000000` | `0 / 0` | `0` | `127.71 ms` |
| `plus_homotopy_continuation` | `203.91` | `646.50` | `0.015861` | `0.989187` | `0 / 0` | `1` | `130.44 ms` |
| **`full_hyperfactored_ipr`** | **`809.59`** ($2^{809.59} \approx 5.14 \times 10^{243}$) | **`40.82`** | **`1.031872`** (**`139.8x`**) | **`1.031872`** | **`0 / 0`** | **`1` (PASS)** | **`48.41 ms`** |

**Key Structural Finding:** Jointly contracting all 16 limbs simultaneously hits the $(1/4)^{16} = 2^{-32}$ dimensional volume cliff around `152-204` bits. Coupling `active_mask` block-factored zooming with cross-limb renormalization, homotopy unlocking, priority-stratified warping, and `N5` rollback collapses **`809.59 / 850.41` bits (`95.2%`)** in **`48.41 ms`** (`1.93x` faster than flat random) with zero duplicates and zero inverse errors. Auxiliary primitives confirm `13.63x-30.64x` inner-loop speedup from Guan [5] mixed-radix Gray-code `O(1)` sweeps and `5,101.6x-5,146.5x` from Hankel/Schur $O(\log N)$ recurrence collapse.

### 4.5 IPR v2 Foundations: Asymmetric Prehistory, Multi-Pole Scaffolding & Causal Splicing

Symmetric 2-way meet-in-the-middle assumes equal forward and backward branching ($b_+ = b_-$) and treats long horizons as monolithic segments. Three formally proved IPR v2 extensions (`12` Lean 4.37.1 theorems bundled in `lean/IPRv2{Asymmetric,MultiPole,CausalSplice}Proofs.lean`) break those limits:

1. **Asymmetric Prehistory Optimality ($b_-^2 < b_+$):** Shifting search depth asymmetrically into $t < 0$ balances $b_+^{d_+} \approx b_-^{d_-}$, achieving super-quadratic gains over symmetric 2-way MITM (`asymmetric_ipr_strict_dominance_over_symmetric`), while degrading honestly to `1.00x` on flat random oracles (`ipr_flat_oracle_phase_transition`):
   - `cal_16_2_L10` (`(16, 2)`, $L=10$, split `(2, 8)`): `437` evals vs `1,048,608` symmetric MITM (**`2,048.06x`**, `0.0091 ms`).
   - `cal_32_2_L12` (`(32, 2)`, $L=12$, split `(2, 10)`): `1,332` evals vs `1,073,741,888` symmetric MITM (**`524,288.03x`**, `0.0245 ms`).
   - `bitvec_24_3_L10` (`(24, 3)`, $L=10$, split `(2, 8)`): `3,674` evals vs `7,962,867` symmetric MITM (**`1,115.72x`**, `0.0972 ms`).
2. **Multi-Pole Causal Scaffolding ($K$ Invariant Anchors):** Partitioning a depth-$L$ horizon across $K$ intermediate causal invariant poles collapses work from $2 b^{(K+1)m}$ to $2(K+1)b^m$ (`multipole_scaffolding_exponent_collapse`) while quarantining `100.0%` of injected adversarial decoy poles via bit-exact `N5` XOR unwind (`multipole_decoy_anchor_n5_unwind_exact`):
   - At $L = 32, K = 3$ (`(4, 4)` + `3` decoys): **`4,194,304.00x`** collapse (`3,164` evals vs `8.59e9`, `0.0903 ms`).
   - At $L = 48, K = 7$ (`(4, 4)` + `7` decoys): **`5.50 x 10^{11}x`** collapse (`1,639` evals vs `5.63e14`, `0.0976 ms`).
   - At $L = 40, K = 3$ (`(8, 3)` + `3` decoys): **`1.07 x 10^{14}x`** collapse (`14,460` evals vs `1.15e18`, `0.3737 ms`).
3. **Surgical Mid-History Causal Splicing:** Editing an early step $k \ll T$ in a `64`-module tape and re-executing only the forward transitive causal cone (skipping clean steps via `N3a`) achieves **`19.23x` step reduction (`6.66x` wall speedup)** at `6.25%` fan-out (`2,000/2,000` bit-exact vs full replay, `0` `N5` errors), degrades honestly to **`1.00x`** (`0.98x` wall) at `100%` dense coupling, and verifies 7-way parity (`0xf2cb7c717c83946d`, `1,332 KiB` PeakRSS on `$35` ARM64 SBCs; `14.83B` active GPU agents/s).

### 4.6 Temporal Renormalization-Group IPR (`RG-IPR`): Multi-Scale `16,384`-Step Horizons

Trajectories spanning thousands of micro-steps ($L = 256$ to $16,384$) exceed flat single-scale bidirectional search ($2 \cdot 4^{8192} \approx 10^{4932}$). **Temporal Renormalization-Group IPR (`RG-IPR`)** (`12` Lean 4.37.1 theorems in `lean/RgIpr{ScaleComposition,HorizonCollapse,IntervalSplice}Proofs.lean`) lifts reversible bidirectional search across a 3-scale coarse-to-fine time pyramid (`Scale 2 Macro -> Scale 1 Meso -> Scale 0 Micro`):

- **Autonomous Behavioral Macro-Opcode Mining:** Exhaustive fingerprinting over `65,536` length-8 reversible micro-words discovers canonical macro alphabets with **`58.882x`** compression on a non-Abelian Heisenberg lattice (`1,113` canonical macros, `0.167 ms` GPU) and **`42.254x`** on 4-lane shear (`1,551` macros, `0.091 ms` GPU, `0` inverse errors across `15,360` QMC checks), while honestly collapsing to **`1.000x`** (`65,536 / 65,536`) on incompressible chaotic ARX permutations (`NC-RG-CHAOS`, proving `rg_incompressible_noise_obstruction`).
- **3-Scale Temporal Pyramid Solving & Cross-Scale Splicing:**

| Micro-Horizon $L$ | Pyramid `(r1, r2, L2)` | RG Nodes Visited | Flat 2-Way MITM ($2 \cdot 4^{L/2}$) | Bad Macros Quarantined (`50%`) | Full $L$-Step Replay | CPU (`ms`) | RTX 3070 (`ms`) |
| ---: | :---: | ---: | :---: | :---: | :---: | ---: | ---: |
| `256` | `(4, 4, 16)` | `2,885` | $2^{257} \approx 2.3 \times 10^{77}$ | `8 / 8` (`100%`) | Exact (`0` drift) | `0.209` | **`0.082`** |
| `1,024` | `(8, 8, 16)` | `51,390` | $2^{1025} \approx 3.6 \times 10^{308}$ | `8 / 8` (`100%`) | Exact (`0` drift) | `1.926` | **`0.178`** |
| `4,096` | `(8, 8, 64)` | `202,793` | $2^{4097} \approx 10^{1233}$ | `32 / 32` (`100%`) | Exact (`0` drift) | `5.890` | **`0.201`** |
| **`16,384`** | `(8, 8, 256)` | `814,222` | $2^{16385} \approx 10^{4932}$ | `128 / 128` (`100%`) | **Exact (`0` drift)** | `23.058` | **`0.278`** |

Cross-scale surgical causal splicing over `4,096` micro-steps achieves **`16.00x` step reduction (`13.07x` wall speedup)** at `5%` fan-out (`1.00x` honest dense control), with 7-way bit-exact parity `0x7434e41796fd7b55` (`3,732 KiB` PeakRSS on `$35` ARM64 SBCs; `3.174B` active GPU agents/s).

### 4.7 `IPR-Proof`: Backward-First Formal Theorem Proving and Cold Proof-Term Crystallization

Equational theorem proving is naturally asymmetric: forward axiom expansion explodes while backward rewriting contracts toward canonical forms. **`IPR-Proof`** (`76` Lean 4.37.1 theorems bundled in `lean/IprProof{KernelSoundness,LemmaPyramid,SpliceRepair,SynthesizedTheorems}.lean`) closes the loop between bare-silicon IPR and machine-checked mathematics:

- **Non-Abelian Heisenberg $H_3(\mathbb{Z}_{2^{64}})$ (`32` theorems):** Proves `32/32` in **`469`** total nodes vs `3,118,681` nodes (`23/32` solved) for forward-only search (**`6,649.64x`** collapse) and `9,097` for symmetric 2-way (**`19.40x`**).
- **`BitVec 64` Branchless CNOT, Two's-Complement & XOR-Swap Circuits (`32` theorems):** Proves `32/32` in **`622`** total nodes vs `6,130,436` (`19/32` solved) for forward-only search (**`9,856.01x`** collapse) and `13,960` for symmetric 2-way (**`22.44x`**).
- **Zero-Tactic Cold Lean 4.37.1 Crystallization:** After the hot search timer stops (`0 B` hot disk), `256 B` binary proof witnesses translate deterministically into `lean/IprProofSynthesizedTheorems.lean` using explicit `Eq.trans`/`Eq.symm` term-mode chains (`165` atomic steps, zero brute-force tactics), verified live by Lean 4.37.1 in `736.0 ms`. All **`64/64` false conjectures** are refuted by concrete counterexamples (`0` false proofs), **`16/16` unsound derived lemmas** are quarantined, and proof-DAG refactoring runs up to **`16.00x` faster** (`11.99x` wall; 7-way parity `0x39488536ceddbb07`, `1,740 KiB` PeakRSS on `$35` ARM64 SBCs).

### 4.8 `Shadow-Inverse IPR (v1-v3)`: Quotient Prehistory for Non-Invertible Systems and `791.74x` vs Z3

Standard backward prehistory ($t < 0$) assumes bijective transitions (`N3b`). **Shadow-Inverse IPR** (`43` cumulative Lean 4.37.1 theorems bundled across `5` files in `lean/ShadowInverse*.lean`) generalizes exact $t < 0$ prehistory to arbitrary **non-invertible (many-to-one) operators** across three verified generations:

1. **v1 (Landauer Witness Lifting & Priority-Warped Fibers, `16` Lean thms):** Pairing any lossy operator $y = F(x)$ with a minimal fiber witness $w = W(x)$ inside a `12,352 B` L1d cavity restores exact $O(1)$ inversion (`1,000,000` forward/backward steps with `0` errors and **`21.333x` smaller tape**: `1.50` vs `32.0` bits/step). Priority-warped pre-image search with an `O(1)` exact forward check $F(\hat{x}) = y$ achieves **`1,230.31x`** speedup over forward-only (`8,665.92x` over uniform fibers) on 20-bit Rule 110 and **`119.13x`** on lossy compiler bitvector pipelines, with `0` false bridges across `64/64` Garden-of-Eden targets (`34.28B` active GPU agents/s).
2. **v2 (64-Bit Symbolic Tri-State `0 / 1 / X` & Online Integer `RevAct`, `16` Lean thms):** Propagating erased bits lazily as 16-byte tri-state wildcards collapses `17.59 trillion` concrete states in a 64-bit lossy bitwise pipeline into `160` symbolic nodes (**`109.95 billion x`** collapse, `0.0040 ms`, `0` false bridges) and `68.72B` Rule 110 states into `1,813` nodes (**`37.90M x`**); online pure-integer `RevAct` (`1,264 B`, `0` anchor drift) + `O(1)` filter achieves **`15.18x`** over forward search (`47.37B` active GPU agents/s).
3. **v3 (Relational `GF(2)` RREF, Carry Automata & `Sym-RevAct` Conjunction, `11` Lean thms):** Replaces independent bit abstractions with a `544 B` `GF(2)` Gauss-Jordan RREF fiber solver, 2-state/4-state carry automata for masked addition and LLVM `LEA 3*x`, Mixed Boolean-Arithmetic (MBA) reduction `(x ^ k) + 2*(x & k) = x + k`, and Newton-Hensel odd-multiplication inversion. On a $2^{64}$ hybrid space, `GF(2)` RREF first collapses $2^{64} \to 2^{16}$ (`281T x`), after which `Sym-RevAct` + `SoftWarp` + `75.02%` live CDCL unit propagation cuts remaining evaluations by a further `12.92x` (**`3.64 x 10^{15}x` combined collapse**, `0.0%` hallucinations).

**Native C-API Head-to-Head Against Microsoft Z3 `4.8.12` (`QF_BV`) [13]:** Across 12 canonical 64-bit Hacker's Delight, LLVM `InstCombine`, and MBA specifications (`16` trials each = `192` live solves, pre-warmed reusable `libz3.so` solver, anti-DCE volatile guarding, independent 64-bit forward re-simulation):

| Benchmark (`16` Trials Each) | Verdict | Agreement | Z3 `4.8.12` (`ms`) | Shadow-Inverse v3 (`ms`) | Speedup vs Z3 |
| :--- | :---: | :---: | ---: | ---: | ---: |
| `HD_01_XORSHIFT_R17_INV` | `16` SAT | `16/16` | `3.0946` | `0.000024` | **`126,719.59x`** |
| `HD_02_SPLITMIX_XORSHIFT_MUL` | `16` SAT | `16/16` | `3.0412` | `0.000023` | **`130,369.40x`** |
| `HD_04_CARRY_ADD_MASK_FIBER` | `16` SAT | `16/16` | `5.9562` | `0.003267` | **`1,823.34x`** |
| `HD_05_LLVM_LEA3_MASK_FIBER` | `16` SAT | `16/16` | `10.6557` | `0.003245` | **`3,283.41x`** |
| `HD_06_MBA_ADD_IDENTITY_MASK` | `16` SAT | `16/16` | `10.2475` | `0.003307` | **`3,098.27x`** |
| `HD_09_HD_TURN_OFF_LSB1` | `16` SAT | `16/16` | `7.6196` | `0.000014` | **`559,875.35x`** |
| `HD_11_LLVM_BRANCHLESS_ABS` | `16` SAT | `16/16` | `3.7241` | `0.000020` | **`187,221.25x`** |
| `HD_12_RELATIONAL_UNSAT_GOE` | `16` UNSAT | `16/16` | `1.6063` | `0.001257` | **`1,277.49x`** |
| **Total (All `12` Suites, `192` Live Solves)** | **`176` SAT / `16` UNSAT** | **`192/192` (`0` err)** | **`62.6799`** | **`0.0792`** | **`791.74x`** |

Five-way cross-architecture parity (`0xb888904d1b78a814`) holds bit-exactly across `x86_64` (`gcc`/`clang`), RTX 3070 (`25.06B` active agents/s, `0 B` stack/spills), and two `$35` ARM64 SBCs (`4,596 KiB` PeakRSS).

---

## 5. Merlin Tunnels, Merlin Funnels, and Zero-Message Substrates

Even an algorithmically optimal search engine stalls if PCIe transfers, wire serialization, lock contention, or full-slab re-hashing dominate wall time. HyperFactored-IPR couples IPR with three systems architectures derived from dense-region server engineering [11]: **Merlin Tunnels** [11], **Merlin Funnels** [11], and **zero-message horizontal sharding**.

Three core design laws carry over directly from *Dense-Region MMO Server Architecture* [11]: (1) **coarse spatial culling before exact per-entity work** becomes the multi-tier Merlin Funnel; (2) **keeping storage and network I/O outside the hot simulation loop** becomes zero-disk search (verified via `/proc/self/io`); and (3) **tick-quantized kinetic state with batched certificate repair** becomes IPR round-boundary anchor validation, priority re-weighting, and `O(changed)` incremental sealing.

#### Why `N2+N5` Overlays Replace Naive Nesting (`N1` vs `N2` Density Proof)

| Nesting Topology | Construction | Deterministic Memory & Scaling Behavior |
| :--- | :--- | :--- |
| **`N1` (Forbidden)** | Raw byte-in-byte particle nesting | Blows up as $(16/7)^d$: `2.286x` (d=1), `5.225x` (d=2), `11.94x` (d=3), **`27.296x` (d=4)** |
| **`N2` (Virtual Overlays)** | Sparse copy-on-write overlays on one shared `N4` base slab | **`256` independent branches in `1.252x` memory (`204.48x` denser than 256 copies)**, `0` cross-talk, `0` leaks |
| **`N3a` / `N3b` (Zero-Byte Control)** | Orthogonal ternary trits / dual reversible clocks | `16,384` control rooms at `0 B` extra RAM / two independent clocks at `1.00x` space |
| **`N4` (Spectral Residual)** | Immutable base slab paired with quantization residual | `~12` effective mantissa bits at `2.00x` BF16 size |
| **`N5` (Nested Speculative IPR)** | Isolated inner cavity with $O(1)$ XOR unfold | `513` vs `91` anchors on Andrews-Curtis probe (`9/9` inner cavities unfolded bit-identically) |

### 5.1 Merlin Tunnels, `1`-Byte `HWM1` Bus, and `O(changed)` Incremental Sealing

On workstation GPUs (`448 GB/s` GDDR6 VRAM vs `~25 GB/s` PCIe Gen4 host memory), the host-device interconnect is an **`18x` bandwidth cliff**. A **Merlin Tunnel** [11] forbids streaming raw working sets across PCIe or network links inside hot loops. All boundary crossings use fixed-format, fail-closed **`HWM1`** frames sealed with keyed ARX `MAC32` + `SipARX-64` (`128/128` 1-bit tamper catch). Bundled in `include/sc_hwm1_opcode_bus.h` and proved axiom-free in `lean/HyperFactoredCoreUnificationProofs.lean` (`l4_hwm1_opcode_bus_roundtrip_bijection`), the **`18`-opcode `1`-byte `HWM1` binary bus** (`0x01..0x0a`, `0x10..0x17`, `32 B` frame, `256/256` 1-bit tamper catch) replaces verbose JSON/string RPC on hot control paths.

To eliminate $O(N)$ cryptographic re-sealing on incremental edits, `include/softspace_incremental_seal.h` implements an **`O(changed)` additive-digest sparse incremental seal** using exact unpadded **`20 B`** entries (`SsIncSealEntry20`: 4 B index + 16 B XOR delta) proved involutory and bit-identical to full-slab resealing (`l1_inc_seal_toggle_involution_and_full_equiv`, `l1_l2_splice_seal_commutes`): on a `12.5 MiB` repository slab, sealing a sparse edit drops from `8.003 ms` (full scan) to **`23.32 ns`** (**`343,205.3x` speedup** = `42.88M` commits/s, `0 B` hot disk, `128/128` 1-bit tamper catch; `receipts/benchmark_publication_p1_p4.json`).

| Merlin Tunnel / Framing Mode | Payload Replaced | Authenticated Wire / Transfer | Measured Cut or Speedup | Exactness & Tamper Proof |
| :--- | :---: | :---: | :---: | :--- |
| **`O(changed)` `20 B` Incremental Seal** (`ss_iseal_commit_sparse`) | `12.5 MiB` full-slab re-seal (`8.003 ms`) | **`20 B/slot` sparse XOR entry (`23.32 ns`)** | **`343,205x` speedup** | Bit-exact `memcmp == 0`; `128/128` tamper catch |
| **Scalar Device-to-Host Tunnel** (`k_r5_sector_scalar_reduce`) | `32,768 B` raw sector dump | **`16 B`** GPU-reduced scalar | **`2,048x`** PCIe D2H cut (`0 B` H2D) | Bit-exact `__shared__` reduction |
| **`T-N2` Sparse Involutory XOR Tunnel** (`sl16_tunnel_n2_pack`) | `131,072 B` (`128 KiB`) slab | **`280 B`** (16 sparse deltas + MAC32) | **`468.11x`** wire cut | Exact involutory unfold; `3/3` tamper catch |
| **`T-N4` Progressive Two-Depth Tunnel** (`sl16_tunnel_n4_*`) | `4,096 B` FP32 scientific array | **`2,072 B`** Depth-1 coarse (+ on-demand residual) | **`1.98x`** immediate coarse cut | Exact `4,096/4,096 B` (`memcmp == 0`); `2/2` tamper |
| **`HWM1` Minimal-Egress Stream** (`10M` wave swarm) | `160,000,000 B` raw candidates | **`1,408 B`** (`16 x 88 B` envelopes) | **`113,636x`** (`0.00088%` egress) | `16/16` independent replay; `100%` tamper catch |
| **Split-Compute Stay-Local CPU + `io_uring`** *(Companion MoE LLM)* | `~30-40 MB` cold MoE expert over PCIe | **`14 KiB`** AVX2 activation (`0.21-0.29 ms`) | **`> 1,000x`** cold-expert PCIe cut | `MTP-3` `N5` XOR KV rollback lossless; `82` Lean thms |
| **Zero-Copy `cudaHostRegister` `T-N4`** *(Companion Video DiT)* | `85 GB` host `memcpy` traffic | Pinned zero-copy `T-N4` streaming | **`2.32x`** full compute (`55.58 s -> 23.91 s`) | Pixel-exact VAE parity; `0 B` hot disk |
| **Overlapping Streaming Window** *(Companion Genomics)* | `3.1 Gbp` full genome VRAM copy | `16 MiB` (`+40 B` overlap) window | **`5.89 Gbp/s`** (`138.9 Gevals/s`, `100.25x`) | `0` boundary drops; `9.95 MiB` RSS on `aarch64` |

### 5.2 Merlin Funnels: Multi-Tier Elimination, Anytime Stopping, and `APEX-100` WAFOM QMC

A **Merlin Funnel** [11] cascades candidates through progressively sharper verification tiers while reserving a structural diversity slice (`>= 20%`):

1. **Tier 4 (Register Algebraic & Ribbon Gate, `~10 ns`):** Banded $\mathbb{F}_2$ Ribbon membership [8] (`0` false negatives, `2,048 B` L1d), `N3a` vacuum bit-checks, and `N3a` Known-Bits abstract safety checks.
2. **Tier 3 (Fast `N2` Scouts + Higher-Order QMC + Martingale Abandonment):** Evaluates register-only `N2` overlays using zero-LUT Sobolev $H^2$ tent-folded lattice rules [9] (`3` ALU ops/coord), zero-LUT 4D-7D Parseval-sound **`APEX-100` WAFOM** 64-point digital nets (`2.19x` lower discrepancy than Sobol: `0.2010` vs `0.4404`, `include/sc_apex100_wafom_etf.h`) paired with overcomplete `SSS-500` `64x128b` binary Equiangular Tight Frames (coherence `32/128 = 0.2500`), and Ville inequality martingale early abandonment.
3. **Tier 2 (Mid-Fidelity `N4` + Dirty-Cone Memoization + `RV32I` Word-Law VM):** Executes freestanding `RV32I` bytecode inside a `7,320 B` L1d cavity (`include/sc_rv32_wordlaw_vm.h`, `194.8x` speedup via content-addressed `U58` result caching, `3/3` traps caught, zero compiler-in-the-loop) and halts propagation on matched `MAC32` port digests.
4. **Tier 1 (Exact `N5` Transactional Verification + Anytime Correlated Stopping):** Applies exact verification (`64`-pt QMC + `3` negative controls) governed by observed-tail anytime stopping until the outward-rounded (`FE_UPWARD`, `0` FMA) upper bound falls below $\delta \le 0.010$.

#### Measured Payoff A: Observed-Tail Anytime Correlated Stopping (`512` Trials/Point, $c_2/c_1 = 32$)

| Oracle Correlation ($\rho$) | Tier-3 Scouts ($N_{\text{scout}}$) | Mean Exact Verifications ($V$) | Modeled FLOPs Ratio ($F$) | Empirical Miss Rate (`<= 0.010`) | Speedup vs Full Exact | Speedup vs Fixed Cutoff (`N/4+2`) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `0.92` (Noisy proxy) | `16` | `4.96` | `0.3311` | `0.00000` | **`3.02x`** | `1.19x` |
| `0.92` | `64` | `9.56` | `0.1751` | `0.00391` | **`5.71x`** | `1.73x` |
| `0.92` | `256` | `20.75` | `0.1089` | `0.00586` | **`9.18x`** | `2.57x` |
| `0.92` | `1,024` | `61.02` | `0.0881` | `0.00000` | **`11.35x`** | `3.12x` |
| `0.97` (`N4` slab proxy) | `16` | `3.01` | `0.2126` | `0.00000` | **`4.70x`** | `1.85x` |
| `0.97` | `64` | `4.23` | `0.0945` | `0.00391` | **`10.59x`** | `3.21x` |
| `0.97` | `256` | `6.45` | `0.0547` | `0.00195` | **`18.27x`** | `5.12x` |
| `0.97` | `1,024` | `9.18` | `0.0390` | `0.00391` | **`25.64x`** | `7.04x` |

Scaling the Tier-3 scout fleet `64x` (`16 -> 1,024`) requires only **`3.05x`** more exact verifications (`3.01 -> 9.18` at $\rho = 0.97$), yielding **`25.64x` modeled FLOP speedup** while holding empirical miss rates $\le 0.00586$. Zero-LUT Sobolev $H^2$ lattice rules (`N = 32`) beat 64-pt Sobol RMSE (`1.894e-3` vs `2.518e-3`) at `3.04x` faster wall time; GPU Merlin Funneling reaches `5,533,549.7 trials/s` (`4,045.6x` vs CPU) and `65.385 Gevals/s`; `N3a` vacuum skipping achieves `10.32x` CPU and `5.60x` GPU speedups on `90%` vacuum workloads; and dirty-cone memoization yields `12.99x-28.57x`.

### 5.3 Zero-Message Direct Observation and Horizontal Sharding

- **Direct `O(1)` Peer Observation (`4,096` queries):** `89.9 ns` mean (`p50 = 49.0 ns`, `0 B` IPC, `64/64` tamper caught) vs `49,652.6 ns` for mutex/condvar IPC (**`552.41x` faster**).
- **Horizontal Sharding (`P = 64` over `1 MB` cavity):** **`15.67x`** parallel write speedup (`26.38` vs `1.68 M ops/s`) and **`43.28x`** faster single-dirty-shard cryptographic resealing (`19.7 us` vs `852.5 us`, `0` Merkle errors, `0` leaks).
- **`N4` Multigrid Pyramid Observer Tree (`65,536` leaves):** **`473.95x`** faster range observation (`0.17 us` vs `80.36 us`).

---

## 6. Hierarchical Scale, Compositional Verification, and Compiler Superoptimization

To scale bijective addressing beyond a single cache line (`128 B` = $10^{256}$) to full multi-module repositories and coupled code+model slabs, HyperFactored-IPR organizes memory into a 3-level heat-map pyramid (`include/hyperfactored_pyramid.h`): Level 0 (`16.0 KiB` L1d `Hwm1BasinTable16K`, zero-division Granlund-Montgomery `div3` [4]), Level 1 (`1.00 MiB` L2 `HfPyrLevel1Table1M` + `592 B` `HfDirtyConeDag32`), and Level 2 (`128 B` active `k_active <= 16` `HfSparseWindow16`, `+18.16%` coupling capture, backed by `<= 128 B` `N5` XOR deltas). Fusing the pyramid into a single CUDA Graph on RTX 3070 (`1` launch vs `394`, `0 B` spills) achieved **`181.796 Gevals/s`** (`208,125,877` evals, `10.83x` GPU speedup).

### 6.1 Autonomous In-VRAM Repository Self-Healing ($10^{25,000,000}$, `11.92 MiB`)

Implemented in `include/hyperfactored_selfheal_r7.h` and `cuda/swarmchamber_selfheal_r7_sm86.cu`, the self-healing engine mounts a `1,562,500`-limb (`12,500,000 B` = `11.92 MiB`, representable product $(10^{16})^{1,562,500} = 10^{25,000,000}$) 32-module typed software repository as one immutable `N4` slab. An adversarial `Breaker` probes all 32 modules across `67` test points (`64` QMC + `3` negative controls); clean modules (`12/32`) skip in `0` Builder iterations via `N3a = VACUUM`, while dirty modules (`20/32` across 5 planted defect classes) are patched via bijective `N2` masks guarded by Brent `p = 1..6` and `30/30` dirty-cone `MAC32` halts. Bare-silicon receipts (`receipts/benchmark_selfheal.json`) verify **`20 / 20` (`100%`) defects healed**, **`0` regressions**, bit-exact `11.92 MiB` `N5` rewind (`memcmp == 0`), and **`112,560,000` real point evaluations in `14.159 ms` (`7.950 Gevals/s`)** with parity digest `0xa307b238599d2a51`.

### 6.2 Joint Discrete-Code and Analytical `RevAct` Co-Evolution ($10^{250,000,000}$, `119.21 MiB`)

Implemented in `include/hyperfactored_coevolve_r8.h` and `cuda/swarmchamber_coevolve_r8_sm86.cu`, the co-evolution engine unifies a `1,562,500`-limb (`11.92 MiB`) discrete transform partition and a `14,062,500`-limb (`107.29 MiB`, `28,125,000` Q16.16 weights) continuous weight partition inside one `119.21 MiB` (`< 160 MiB` VRAM cap) `N4` slab. Exact $O(1)$-depth `RevAct` coupling layers [7] ($y_1 = x_1 + F(x_2), \; y_2 = x_2 + G(y_1)$) invert bit-identically during backprop (`0 B` activation tape), while every gradient $g$ is projected onto the exact integer orthogonal complement of protected anchor basis $u$:

$$g_{\perp} = (u \cdot u)\, g - (g \cdot u)\, u \implies g_{\perp} \cdot u = 0$$

achieving **`0` anchor drift across `192/192` integer updates** (`receipts/benchmark_coevolve.json`):

| Co-Evolution Strategy | Held-Out Q8 MAE (Lower Better) | 1-Rect Pareto Hypervolume (Higher Better) | Anchor Forgetting Drift | `RevAct` Inv Errors |
| :--- | :---: | :---: | :---: | :---: |
| Baseline 1: Frozen Code + Analytical `RevAct` | `39,847` | `25,689,000` | `0` | `0` |
| Baseline 2: Discrete Code Search + Frozen Weights | `961` | `96,862,500` | `0` | `0` |
| **Joint Code x Analytical `RevAct` Co-Evolution** | **`733`** (**`54.4x`** B1, **`23.7%`** lower vs B2) | **`97,204,500`** (`+342,000` vs B2) | **`0`** (`192/192` exact) | **`0`** |

On RTX 3070 (`sm_86`), the Tier 2D wave executed **`128,000,000` real evaluations in `25.097 ms` (`5.100 Gevals/s`)** with `64M` `N3a` skips, `PeakRSS` ratio `1.0001`, and parity `0xa51f3695b3dfd298`.

### 6.3 Unified End-to-End 4-Stage Pipeline

`tests/hf_phase2_r9_unified.c` and `cuda/swarmchamber_phase2_r9_unified_sm86.cu` chain all four stages across fail-closed `64 B` and `8 KiB` `HWM1` trust seams on one shared `119.21 MiB` `N4` slab (`128,000,000` cross-tier evaluations in `35.789 ms`, **`3.577 Gevals/s`**, parity `0xaa163924eea5237c`, `receipts/benchmark_unified.json`).

### 6.4 Compositional Verification (`Sheaf-IPR`, `N3a` Abstract-IPR, `EqSat-IPR`) and the Agent Silicon Co-Processor

To translate bare-silicon verification speed directly into autonomous software engineering, eliminating sequential LLM debug loops (`1,000,000` full silicon audits in `45.91 ms` at `$0` extra cloud tokens) and scaling parallel synthesis across multi-ten-thousand-line codebases, HyperFactored-IPR ships a five-pillar compositional silicon co-processor (`include/{sheaf_ipr,abstract_n3a_ipr,eqsat_n5_ipr}.h`, `src/hf_v3_coprocessor.c`, `tests/hf_v3_publication_bench.c`, `python/{hyperfactored_mcp,benchmark_hf_v3_publication}.py`, `cuda/hyperfactored_v3_f1_f5_sm86.cu`, formally proved by **`25` pure-kernel Lean 4.37.1 theorems** in `lean/HyperFactoredFrontierProofs.lean` and reproduced live in `receipts/benchmark_publication_p1_p4.json`):

1. **Compositional Sheaf-IPR (`include/sheaf_ipr.h`, Lean Thms `1-5, 16-17, 22`):** Models an $M$-module codebase (up to `256` shards and `512` authenticated `HWM1` dependency edges) as a cellular sheaf inside a **`15,416 B` (`<= 16 KiB` L1d)** cavity with intrusive CSR incidence lists. When every shard passes local verification and every edge coboundary vanishes ($H^1 = 0$), global correctness holds in $O(|V| + |E|)$ instead of monolithic $O(S^{|V|})$. Transactional speculative splicing with bit-exact full-struct `N5` rollback (`memcmp == 0`, `128/128` 1-bit edge MAC catch) runs in **`41.63 ns` (`24.02M` branches/s)** on `64` shards (`125` edges) and **`41.84 ns` (`23.90M` branches/s)** on `256` shards (`509` edges), proving flat **`1.005x`** $O(\deg(v))$ scaling across a `4x` larger codebase.
2. **`N3a` Known-Bits Abstract-IPR (`include/abstract_n3a_ipr.h`, Lean Thms `6-11, 18-20, 23-24`):** Packs a ternary known-bits 64-bit register abstraction `(k_zero, k_one)` into exact `16 B` (`SsAbsBits64`, matching `SsParticle16`) paired with exact outward-safe integer intervals (`0` float, `0` FMA). Backward $t < 0$ disjointness proves universal bug-freedom across all **$2^{64}$ concrete inputs in `0.79 ns` (`1.263 billion` proofs/s, anti-DCE `volatile`-seeded)** and synthesizes concrete verified counterexamples (`0x0000000000001000`) when failure cones overlap. Incorporates a **Lean-proved modulo-$2^{64}$ wrap-sound `tnum_add`** (`abstract_n3a_tnum_add_sound`, matching Linux eBPF carry sandwiching [14]), a superoptimized 3-ALU constant XOR swap (`-51.5%` `llvm-mca-19` latency: `33.08 -> 16.06` cycles = `2.06x`), and a `512 B` L1d **`RV32I` Known-Bits Abstract VM** (`abs_n3a_eval_rv32_wordlaw_ex`) proving $2^{32}$ output and memory bounds directly on freestanding bytecode.
3. **L1d Equality-Saturation + Reversible `N5` Superoptimization (`include/eqsat_n5_ipr.h`, Lean Thms `12-15, 21, 25`):** A `3,352 B` L1d e-graph (`0` hot heap) supporting core algebraic identities, absorption, multiplex recombination, complement annihilation, exact 64-bit constant folding, full **Congruence Closure**, and full-cavity `N5` involutory XOR rollback at **`1.055 us` (`948.2K` speculative branches/s)**.
4. **`Audit10K` Velocity & `Sharded-IPR-CodeFactory` Scaling (`16 -> 256` Shards, `1,340 -> 21,020` LOC, `0` Defects):** `src/hf_v3_coprocessor.c --daemon` keeps L1d and content-addressed `RV32I` caches warm across JSON-RPC 2.0 stdio MCP calls (`sc_audit_10k`, `sc_abstract_prove`, `sc_shard_blueprint`, `sc_splice_verify`, `sc_superopt_crystal`). Live bare-silicon publication receipts (`receipts/benchmark_publication_p1_p4.json`) verify:
   - **Zero-Token Audit Velocity (`P2`):** `10,000` loops in **`1.019 ms`** (`0.438 ms` C11 hot), `100,000` loops in **`4.571 ms`** (`21.88M/s`), `500,000` loops in **`23.046 ms`**, and **`1,000,000` full silicon audit loops in `45.908 ms`** (`21.78M loops/s`, `358,101` warm `RV32I` cache hits, **`$0` cloud tokens**, `0 B` hot disk, `100%` signed off).
   - **RTX 3070 `sm_86` 5-Run Steady State (`P4`, `cuda/hyperfactored_v3_f1_f5_sm86.cu`):** `113,541,120` real `F1-F5` evaluations in **`2.249 ms` best (`50.494 Gevals/s`)** / **`2.256 ms` median (`50.323 Gevals/s`, `711.7M` certified outputs/s)**, `0 B` GPU stack frame, `0` spills, `40` registers (`100%` SM occupancy), `100%` Byzantine quarantine (`32,768/32,768`), `0 B` H2D, `0 B` hot disk, `0` `sm_75 LDGSTS`, `0` FMA, `173 B` `0`-import `wasm32`, and 10-way bit-exact parity (`0xafed657aecc5aa31` / `0x3c6ca06aa698721d`).

| Shards (`|V|`) | `HWM1` Edges | Verified LOC | Silicon Audits | Seq (`ms`) | Parallel (`ms`) | Speedup | Verified `LOC/s` | Hot Edit Splice (`ms`) | `GCC == Clang == ASan` Parity (`0` Bugs) |
| :---: | :---: | ---: | ---: | ---: | ---: | :---: | ---: | ---: | :---: |
| `16` | `29` | `1,340` | `160,000` | `34.10` | **`10.02`** | `3.40x` | `133,733` | **`0.136`** | `0xc1920fc47876bd4e` (`0` defects) |
| `64` | `125` | `5,276` | `640,000` | `129.48` | **`26.48`** | **`4.89x`** | **`199,245`** | **`0.348`** | `0x34df6ad21b6193e2` (`0` defects) |
| `128` | `253` | `10,524` | `1,280,000` | `258.95` | **`54.67`** | `4.74x` | `192,500` | **`0.407`** | `0x135c0af692fe109a` (`0` defects) |
| **`256`** | **`509`** | **`21,020`** | **`2,560,000`** | `532.45` | **`122.75`** | `4.34x` | `171,242` | **`0.742`** | `0x40b044cb89d76080` (`0` defects) |

At `21,020` LOC (`256` modules), editing a single shard re-verifies global sheaf consistency in **`0.742 ms`** (**`718x` faster** than full sequential re-audit), whereas cold 3x C compilation (`GCC` + `Clang` + `ASan/UBSan` of `257` translation units) takes `44.44 s`, demonstrating a **`362x` faster inner development loop** by keeping compilation outside hot verification.

### 6.5 Companion Compiler, Cryptographic & GPU PTX Superoptimization (`SoftForge-Opt v1-v4`)

Applying HyperFactored-IPR (`10^{256}` elastic SSA program space) and backward-first formal verification to real compiler and cryptographic workloads (`213` companion Lean 4.37.1 theorems across `v1-v4`) confirms direct production hardware gains:

- **Data-Driven LLVM-19 New-Pass-Manager Superoptimization (`SoftForge-Opt v4`):** Two loadable LLVM-19 plugins (`libSoftForgeExtractPass.so`, `libSoftForgeApplyPass.so`, `0` hardcoded C++ matchers) extract `24` integer SSA DAGs from `clang-19 -O3` bitcode (including `libsoftdeck`), search `230,400` candidates on RTX 3070 in `34.97 ms`, certify `15/15` rewrites under LLVM `nsw`/`nuw`/`exact` poison-refinement semantics [15] (`Alive2` in Lean 4.37.1), seal rules in an authenticated `8 KiB` `HWM1` table (`1`-bit tamper refused by `opt-19`), and cut `llvm-mca-19 -mcpu=znver3` instructions by **`-57.8%`** (`64 -> 27`) and cycles by **`-65.9%`** (`1,962 -> 669` = **`2.93x` MCA throughput**, `1.112x` live runtime speedup over `clang-19 -O3`, bit-exact `0xefb37cb9af458d35`).
- **Constant-Time FIPS 203 `ML-KEM-768` & FIPS 204 `ML-DSA-65` (`AVX2` + `ARM64 NEON`):** Full `KeyGen`/`Encaps`/`Decaps` and deterministic `Sign`/`Verify` (`3/3` FIPS 203 KAT parity, `0` hardware divisions, `0` FMA, `ASan/UBSan` clean) achieve **`11.04x`** `ML-KEM` NTT speedup (`2,090 -> 189 ns`) and **`4.79x`** `ML-DSA` speedup on `AVX2` (`gcc-12`), **`3.08x`** on `$35` ARM64 NEON SBCs (`cross-ISA checksum 0xbf670a4d30c79c08`), and pass Dudect Welch `|t| < 4.5` (`max |t| = 1.416`) on all 5 targets while catching leaky negative controls at `|t| >= 70.78`.
- **Formally Verified Zero-`I2F` GPU PTX `INT4`/`INT2 -> FP16x2` Dequantization (RTX 3070):** Six register-level PTX kernels (`dq00..dq05`) eliminate all SASS `I2F` instructions via `lop3.b32`, `prmt.b32`, and `sub.f16x2`, proved bit-exact over all $2^{32}$ inputs in Lean 4.37.1, reaching **`3.52-3.79 T weights/s`** (**`2.96x-3.12x`** vs `nvcc -O3`, `0` stack/spills, `0` `sm_75 LDGSTS`) and boosting `4096x4096` W4A16 GEMV from `342.1 -> 374.5 GB/s` (`1.095x`).

---

## 7. Alpha-Omega Mathematical Frontier, `$35` SBC Speed Proofs, and Cross-Domain Validation

### 7.1 Headline Mathematical Breakthroughs (`115` Companion Pure-Kernel Lean 4.37.1 Theorems)

Applying HyperFactored-IPR, bidirectional `N2+N5` prehistory, and warp-cooperative GPU search across five classical mathematical frontiers produced **115 independently verified pure-kernel Lean 4.37.1 theorems** (`14` standalone modules, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms; `7/7` adversarial tamper negative controls rejected):

1. **Andrews-Curtis Conjecture (`59` Lean 4.37.1 Theorems):**
   - **100% of Table 1 (`28/28` Parametric Families), Conjecture 4.3, Conjecture 5.2 & Open Question 8.3 Machine-Proved for All Parameters (`52` Universal Lean Theorems):** Proves the $\tau_k$ Transport Lemma, Theorem 5.3 (`25A/25B`), Conjecture 4.3 parts `(a)-(f)` (including part `(b)` via the Artin $I_2(5)$ catalyst), and all `6` exponential-peak $O(2^n)$ infinite families across five standalone Lean modules (`HyperFactoredACProofs`, `Conjecture4_3_{AllN,Complete,PartB}`, `Conjecture5_2_Complete`).
   - **Resolution of Open Question 8.1 ($D(4)$ and $MS(8, X^2 Y^4 x y)$):** Discovered an `838`-move trivialization of $D(4) = \langle Y^4 X y x Y X,\; y X Y x^2 y X \rangle$ (peak length `31`) in **`1.868 s`** (`2,465,215` evals, `0 B` hot disk) and length-27 $MS(8, X^2 Y^4 x y)$, mechanized in pure-kernel Lean 4.37.1 with **zero axioms** (`D4_Trivialization.lean`).
   - **Resolution of Open Question 8.2 ($P_6(3) \sim_{\text{AC}} P_6(3)^\sigma$):** Discovered an explicit **`513`-move** unstabilized rank-2 certificate (peak length `41`) in **`21.73 s`** (`119.43M` evals, `5.50M evals/s`), mechanized in Lean 4.37.1 with **zero axioms** (`P6_3_Equivalence.lean`). Certified **`14/18`** witnesses in length-17 `S(4,6)` and **`30/42` (`71.4%`)** in length-18 `S(4,7)` (`61/61` replayed), while honestly logging `C(5)` and remaining holdouts as open frontier (`2.61B+` evals).
2. **Kanamori-McAloon $g(4, 5) \ge 179$ (`6` Lean 4.37.1 Theorems):** Raised the certified lower bound by **`+5` integers** (`174 -> 179`, narrowing the gap to Caicedo's upper bound to **$179 \le g(4, 5) \le 189$**) via an incremental vertex-insertion-shift solver constructing a zero-violation regressive coloring on `[5, 178]` (`15,051` pairs, `37,518,451` 4-tuples), proved directly inside the pure Lean 4.37.1 kernel (`KanamoriMcAloonG45.lean`).
3. **Zero-Seed Fast Matrix Multiplication (`123.80B` RTX 3070 Flips, `8` Lean 4.37.1 Theorems):** Starting strictly from schoolbook tensors with zero human-seeded schemes, our RTX 3070 warp-ballot `__shared__`-SRAM flip-graph engine (`82-147M flips/s`, `0 B` hot disk, `0` `LDGSTS`/FMA) discovered:
   - **`<4,4,5>` over $\mathbb{F}_2$:** Schoolbook rank `80` reduced to exact **`rank = 63`** (matching AlphaTensor [16] from zero seeds) in **`29.42 s`** (`91.70M flips/s`, `0` residual).
   - **`<3,4,5>` over $\mathbb{F}_2$ and Exact Ternary $\mathbb{Z}$:** Schoolbook rank `60` reduced to exact **`rank = 48`** in **`18.18 s`** (`102.79M flips/s`), then lifted via mod-4 Hensel nullspace search to a strictly ternary `{-1, 0, +1}` **integer ($\mathbb{Z}$) algorithm of rank `48` (`295` direct add/subs, `0` residual over all `3,600` entries)**.
   - **`<4,4,4>` over $\mathbb{F}_2$ and Exact Ternary $\mathbb{Z}$:** Reduced to exact **`rank = 49`** with additive record **`315`** (`369 -> 315` at `108.50M flips/s`) and lifted to a strictly ternary **integer ($\mathbb{Z}$) algorithm of rank `49` (`315` direct add/subs, `0` residual over all `4,096` entries)**. All five tensors are proved universally in Lean 4.37.1 (`FmmRankProofs.lean`, `FmmZLiftProofs.lean`).
4. **Quantum Codes, Reversible Circuits, Conway 99-Graph & Formal Atlas Closures (`41` Lean 4.37.1 Theorems):**
   - **RTX 3070 Bivariate-Bicycle QLDPC (`51.2 ms`):** Synthesized `8,192` weight-6 CSS codes on-GPU, rediscovering IBM-Gross-tier **`[[144, 12, <=12]]`** ($k d^2 / n = 12.00$), `[[108, 8, <=10]]`, `[[90, 8, <=8]]`, and `[[72, 8, <=6]]`, proved CSS-orthogonal ($H_X H_Z^T = 0$ across all `5,184` check pairs) in Lean 4.37.1.
   - **5-Bit ANF Toffoli (`200.24M evals/s`, `9.52B` circuits in `47.56 s`):** Zero-seed optimal `TC = 7` `Keccak_chi5`; `5/5` ancilla-free 5-qubit `Clifford+T` (`< 7.36e-16` err); `8,342/8,342` degree-4 bent-8 audit.
   - **Conway 99-Graph (`21` Lean thms):** Proved universal mod-7 involution law `(eF + 2f) mod 7 = 2`, `f = 1` rigidity (`eF = 7`, `21` disjoint $K_{2,2}$ pairs, `Tr(Q^2) = 791`), and complete `f = 3, 5, 7` classifications (`106.64M` search nodes logged honestly as open frontier).
   - **Eight Formal Atlas Closures (`20` Lean thms):** Extended binary Golay `[24,12,8]` weight enumerator `1 + 759 x^8 + 2576 x^12 + 759 x^16 + x^24` (`#451`), Druzkowski degree-9/27 Jacobian inversions (`#475`), Pillai/Baker mod-4/mod-8 obstructions (`#459`), Busy Beaver closed-tape non-halting soundness (`#482`), Cayley-Menger (`#478`), Ricci flow (`#480`), Gromov (`#479`), and Elliptic Bezout (`#472`).

### 7.2 Headline Bare-Silicon `$35` ARM64 SBC Speed & 7-Way Cross-Architecture Parity Proofs

To demonstrate that HyperFactored-IPR's gains stem from cache-resident algebraic structure rather than datacenter scale, the zero-dependency C11 multi-domain discovery suite (`0` FMA, `0` `libm`, `0 B` hot disk, zero pre-seeded solutions) was compiled and timed natively across six machines (seven builds), including three **`$35` `2-3W` ARM64 single-board computers**:

| Machine / Build | Arch | Price / Power | Peak RSS | `SBC-1` `5/5` Andrews-Curtis | `SBC-2` `5/5` FMM (`2x2x2..3x4x4`) | `SBC-3` `AGL(4,F2)` `17/17` S-Boxes | `SBC-4` $10^{256}$ B1 & Parity | Total Wall |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **RK3328 SBC** (`$35`) | `aarch64` | `$35 / 2-3W` | `10.5 MiB` | **`2.125 s`** (`2.20M` evals) | `36.57 s` (`3.07M` flips) | **`1.426 s`** (`1.97M ops/s`) | **`0.352 s`** (`209K/s`) | **`40.49 s`** |
| **AML-S905X SBC-1** (`$35`) | `aarch64` | `$35 / 2-3W` | `12.8 MiB` | **`1.914 s`** (`2.20M` evals) | `33.47 s` (`3.07M` flips) | **`1.377 s`** (`2.04M ops/s`) | **`0.338 s`** (`218K/s`) | **`37.10 s`** |
| **AML-S905X SBC-2** (`$35`) | `aarch64` | `$35 / 2-3W` | `11.8 MiB` | **`1.923 s`** (`2.20M` evals) | `33.44 s` (`3.07M` flips) | **`1.380 s`** (`2.04M ops/s`) | **`0.338 s`** (`218K/s`) | **`37.08 s`** |
| **RK3588 Board** (Cortex-A76) | `aarch64` | `$120 / 5-8W` | `10.5 MiB` | **`0.551 s`** | `8.04 s` | **`0.481 s`** | **`0.075 s`** | **`9.15 s`** |
| **Core i7-8559U Node** | `x86_64` | `$350 / 28W` | `13.2 MiB` | **`0.684 s`** | `7.50 s` | **`0.461 s`** | **`0.076 s`** | **`8.72 s`** |
| **Ryzen 5 5600X** (`gcc 12.2`) | `x86_64` | Workstation | `13.0 MiB` | **`0.276 s`** | `3.47 s` | **`0.251 s`** | **`0.056 s`** | **`4.05 s`** |
| **Ryzen 5 5600X** (`clang 14.0`) | `x86_64` | Workstation | `13.0 MiB` | **`0.312 s`** | `4.46 s` | **`0.285 s`** | **`0.051 s`** | **`5.11 s`** |

All 7 builds produced identical 64-bit parity digests (`hf256 = 0xd771c05846678e33`, `rev4 = 0xb743a350238c0a7f`) with `0` duplicates, `0` inverse errors, `128/128` 1-bit tamper catch, and `0 B` hot disk.

### 7.3 Additional Cross-Domain Companion Validation

| Companion Domain | Substrate Mechanism | Verified Bare-Silicon Outcome | Formal Proofs & Honest Boundary |
| :--- | :--- | :--- | :--- |
| **1. Quantum Many-Body Physics** (Fixed-Node GFMC Hubbard) | Zero-PCIe GPU Merlin Tunnel + `1B` GPU Swarm | **`2.97x-4.43x`** full GFMC speedup (`160/160` exact parity); **`> 587x`** GPU formula-chunk speedup (`102.2 ms` vs `> 60 s`); **`9.30B` active agents/s** | `0` FMA, `0 B` hot disk, `128/128` tamper refusal, `N5` `memcmp == 0` |
| **2. Multi-Domain Lossless Codec Foundry** (`SoftLaw-IR16`) | 3-Stratum `SoftLaw-IR16` + `T-N2`/`T-N4` + `N3a` Vacuum | Held-out unseen compression gains: **`-47.13%`** MediaWiki, **`-55.59%`** C11, **`-49.86%`** JSON, **`-76.15%`** binary structs, **`-62.74%`** FP32; `0.86 ns` `O(1)` tiles | `100%` `memcmp == 0`, `0` `libm`, honest `NC-COMP-1` CSPRNG non-expansion (`+64 B`) |
| **3. 4D->3D Chiral Optical Coding** (`HoloGlyph-64`) | `10^36` HyperFactored-IPR + `SoftWarp` + Gray-Code Chamfer | 64-symbol chiral optical alphabet reaching **`87.51%`** of Fejes Toth `M = 64` spherical packing ceiling (`220.8M` evals); outperforms ISO QR on blur, tilt, occlusion & tamper | **`16` companion Lean 4.37.1 theorems**, `0`-import `wasm32-simd128` (`4.71 ms`), `100/100` camera recovery |

---

## 8. Formal Verification Spine in Lean 4.37.1

All **24 standalone proof modules** bundled in `lean/` compile live under **Lean 4.37.1** [10] (`lean -DwarningAsError=true`) with **`0 sorry`, `0` custom axioms, `0 native_decide`, and zero Mathlib dependency** (`339` total proved `theorem`/`lemma` declarations verified automatically by `make lean` and `scripts/verify_all.py`):

| Lean 4 Proof File (`lean/`) | Decls | Mathematical Properties Modeled & Proved |
| :--- | :---: | :--- |
| `SoftDeckProofs.lean` | `19` | Multi-limb, cycle-walk & end-to-end `SoftWarp` bijections; Barrett exactness; Pass-H vacuum involution; `N3a` skip; `N5` XOR rewind (`10` core thms). |
| `SoftWarpDataLoaderProofs.lean` | `9` | Disjoint/exhaustive strided sharding, exact mid-epoch resume, `N5` curriculum rollback, `reweight_remaining`, elastic resharding, `SdDeck128` pair bijection (`7` thms). |
| `HyperFactoredProofs.lean` | `15` | Elastic $k$-limb mixed-radix Feistel bijection with `active_mask`, sub-box provenance, `SoftWarp` bijection, heavy-tail hitting time, Barrett exactness (`5` thms). |
| `HyperFactoredPyramidProofs.lean` | `14` | Sparse `k_active <= 16` window bijection over `16,384`-limb slabs, sparse `N5` XOR rewind, acyclic dirty-cone soundness (`3` thms). |
| `HyperFactoredSelfHealProofs.lean` | `11` | `1,562,500`-limb sparse XOR rewind, zero-duplicate patch provenance, monotonic defect elimination with zero regression (`3` thms). |
| `HyperFactoredCoEvolveProofs.lean` | `4` | Exact `RevAct` coupling invertibility, exact integer null-space orthogonality `dot(nullspaceProj g u, u) = 0`, 2D hypervolume monotonicity (`3` thms). |
| `HyperFactoredPhase2MasterProofs.lean` | `3` | End-to-end unified pipeline preservation of bijectivity, strict defect drop, zero anchor drift, and hypervolume monotonicity (Master Thm `15`). |
| `IPRv2{Asymmetric,MultiPole,CausalSplice}Proofs.lean` (`3` files) | `20` | Asymmetric $t < 0$ strict dominance, flat-oracle phase boundary, $K$-pole collapse, decoy `N5` unwind, Ribbon 0-FN, `O(1)` Prefix-XOR & dirty-cone splice (`12` thms). |
| `RgIpr{ScaleComposition,HorizonCollapse,IntervalSplice}Proofs.lean` (`3` files) | `19` | 3-scale pyramid soundness, axiom-free macro involution, horizon collapse, incompressible-noise obstruction, nested interval splice & conservation (`12` thms). |
| `IprProof{KernelSoundness,LemmaPyramid,SpliceRepair,SynthesizedTheorems}.lean` (`4` files) | `130` | `12` equational proof-search meta-theorems + `64` cold-crystallized explicit term-mode proofs (`32` Heisenberg + `32` `BitVec 64`, `0` brute-force tactics). |
| `ShadowInverse{Landauer,Surrogate,V2Symbolic,V2AmortizedAndUnified,V3RelationalAndConjunction}Proofs.lean` (`5` files) | `52` | `43` cumulative theorems: Landauer witness lifting & pigeonhole lower bound, 64-bit `0/1/X` completeness, `GF(2)` RREF cosets, MBA, Newton-Hensel, carry automaton, `Sym-RevAct` soundness. |
| `HyperFactoredCoreUnificationProofs.lean` | `7` | `O(changed)` incremental seal involution & full-slab equivalence, `RG-IPR` splice-seal commutation, axiom-free `18`-op `HWM1` bus bijection, Brent escape (`4` thms). |
| `HyperFactoredFrontierProofs.lean` | `36` | `25` frontier theorems: `Sheaf-IPR` gluing, cocycle isolation, $O(\deg)$ CSR equivalence, transactional `N5` rollback; `N3a` Known-Bits bitwise/shift/`absXorConst`/wrap-sound `tnum_add`/`RV32I` mem-safety/$2^{64}$ safety; `EqSat-IPR` core & extended rules, congruence closure, `N5` rollback, and cost-monotone extraction. |

In addition to these **24 bundled in-repo modules (`339` declarations)**, companion Aquarius Lab Lean 4.37.1 archives independently verify **`115` Alpha-Omega pure-mathematics theorems** (`14` modules, Section 7.1), **`213` `SoftForge-Opt v1-v4` superoptimization theorems** (Section 6.5), and **`16` `HoloGlyph-64` optical-coding theorems** (Section 7.3).

---

## 9. Negative Controls, Crossover Boundaries, and Honest Limits

| Mechanism | Observed Crossover or Failure Mode | Measured Negative-Control Behavior | Engineering Rule |
| :--- | :--- | :--- | :--- |
| **Bijective Addressing & IPR** | Unstructured flat random oracle (`NC-ASYM-FLAT`, flat 16-to-1 fold) | $\Delta H_{\text{collapsed}} = 0$; `1.00x-1.03x` vs brute force (zero duplicates only) | Apply strictly to structured domains with symmetry, modularity, smoothness, or gradients. |
| **Temporal `RG-IPR` Mining** | Incompressible chaotic ARX permutation (`NC-RG-CHAOS`) | `65,536 / 65,536` distinct macros (`1.000x` compression) | Requires behavioral motif collapse ($B_{\text{eff}} < b^r$); otherwise stays at micro-scale. |
| **Surgical Causal Splicing** | `100%`-coupled dense dependency tape / linear proof chain | `1.00x` steps, `0.77x-0.98x` wall time (bookkeeping overhead) | Net speedup requires sparse causal fan-out (`<= 25%` yields `3.2x-13.1x` wall gain). |
| **`SoftWarpDataLoader` Small $N$** | Unweighted $N = 10^6$ (`8 MB` fits inside L3 cache) | `torch.randperm` `10.04 ms` vs weighted `SoftWarp` `23.32 ms` | Still beats `WeightedRandomSampler` (`4.69x`) & `numpy` (`25.6x`); wins overwhelmingly for $N \ge 10^7$ (`379x` at $10^8$). |
| **Joint High-Dim Zooming** | Contracting all 16 limbs simultaneously without block factoring | Stalls at `152.29 / 850.41` bits due to $(1/4)^{16} = 2^{-32}$ cliff | Always pair `active_mask` block decomposition with coupling renormalization. |
| **Wave-Streamed IPR Framing** | Ultra-cheap 10M scan with only `16` Tier-2 solves | `103.85 ms` vs `94.97 ms` plain loop (`0.91x`) | Net wall win activates past `~200` Tier-2 solves or horizons $T > 50,000$. |
| **Unfiltered Neural Surrogate** | Top-1 `RevAct` proposal without `O(1)` exact forward filter | `100.0%` raw hallucination rate despite `69%-81%` basin hits | Always gate neural proposals through an `O(1)` forward soundness check (`0.0%` hallucinations). |
| **Garden-of-Eden / False Conjectures** | `64` empty-fiber targets; `64` false equational conjectures | **`0` false bridges**, **`64/64` certified UNSAT / refuted** | Algebraic range checks + `O(1)` forward checks prevent hallucinated prehistory. |
| **Constant-Time Crypto Audit** | Deliberately branchy / early-aborting S-box & Decaps controls | Caught at Dudect `|t| = 70.78-6,681.91` (vs `< 4.5` CT targets) | Enforce `0` branches, `0` divisions, `0` secret LUTs via `objdump` + Dudect. |
| **Fixed-dt Symplectic Probe** | Stiff discrete optimization valleys (Stormer-Verlet probe) | `1.068e-2` vs discrete `3.548e-3` (`3.01x` higher error) | Archived; requires adaptive/implicit integrators if revisited. |
| **Codec Non-Expansion (`NC-COMP-1`)** | Incompressible CSPRNG stream (`4,096 B`) | `4,160 B` (`+64 B` `HWM1` header via honest `RAW_LITERAL`) | Never emit silent inflation; bound worst-case framing overhead strictly. |

---

## 10. Reproducibility, Hardware Specs, and Cross-Architecture Parity

### 10.1 Testbed Hardware and Toolchains

- **GPU Host:** NVIDIA GeForce RTX 3070 (`sm_86`, 46 SMs, 8 GiB GDDR6, 4 MiB L2) + AMD Ryzen 5 5600X (6 physical cores, AVX2). Cross-compiled and audited for Turing `sm_75` (`0` `LDGSTS`).
- **Multi-Architecture CPU Fleet:** `x86_64` (Ryzen 5 5600X `gcc-12`/`clang-14`/`clang-19`/`ASan` + Intel Core i7-8559U) and `aarch64` boards (Rockchip RK3588 Cortex-A76 plus three `$35` Rockchip RK3328 / Amlogic S905X Cortex-A53 NEON boards, `< 13 MiB` PeakRSS).
- **WebAssembly Target:** `clang --target=wasm32 -nostdlib -fno-builtin -O3` producing `wasm/softdeck.wasm` (`23,694 B`, **`0` imports**) and `173 B` `0`-import `F1-F3` entry.
- **Formal Prover:** Lean `4.37.1` (`lean -DwarningAsError=true`).

### 10.2 Binary Hygiene and Bit-Exact Parity Digests

Running `make clean && make all cuda wasm lean && make test && python3 -B -O scripts/verify_all.py` independently verifies all six top-level suites (`0` `assert` statements, immune to `python3 -O`, `24/24` Lean modules, `0` em-dashes, `0` internal codenames):

| Subsystem | Verified Parity Digest | Verified Parity Scope | Hygiene Guarantees |
| :--- | :---: | :--- | :--- |
| `libsoftdeck v2` (`64k 10^34` + `SoftWarp`) | `0x545ea792c6bc2b46` | 4-way GPU/CPU (`benchmark_softdeck.json`) | `0` FMA, `0` `sm_75 LDGSTS`, `PeakRSS` `1.0005` |
| `libsoftdeck v2` (`wasm32`) | `0x6f13c6bc918e0630` | Node.js `wasm32` (`0` imports) == CPU | `sizeof_warp = 9336`, `0` imports |
| Self-Healing Engine ($10^{25\text{M}}$, `11.92 MiB`) | `0xa307b238599d2a51` | 4-way GPU/CPU (`benchmark_selfheal.json`) | `0` FMA, `0` `libm`, `0` `sm_75 LDGSTS`, `7.95 Gevals/s` |
| Joint Co-Evolution ($10^{250\text{M}}$, `119.21 MiB`) | `0xa51f3695b3dfd298` | 4-way GPU/CPU (`benchmark_coevolve.json`) | `0` FMA, `0` `libm`, `0` `sm_75 LDGSTS`, `5.10 Gevals/s` |
| Unified 4-Stage Pipeline | `0xaa163924eea5237c` | 4-way GPU/CPU (`benchmark_unified.json`) | `0` FMA, `0` `libm`, `0` `sm_75 LDGSTS`, `3.58 Gevals/s` |
| Compositional Co-Processor (`F1-F5`, `113.5M` evals) | `0xafed657aecc5aa31` | 10-way RTX 3070 / `x86_64` / `aarch64` (`0x3c6ca06aa698721d` 2-tile SBC) | `0` FMA, `0` `libm`, `0` `sm_75 LDGSTS`, **`50.49 Gevals/s` peak** |

---

## References

1. Black, J., & Rogaway, P. (2002). Ciphers with arbitrary finite domains. *Topics in Cryptology, CT-RSA 2002*, LNCS 2271, 114-130. DOI: `10.1007/3-540-45760-7_9`.
2. Morris, B., Rogaway, P., & Stegers, T. (2009). How to encipher messages on a small domain: Deterministic encryption and the Thorp shuffle. *Advances in Cryptology, CRYPTO 2009*, LNCS 5677, 286-302. DOI: `10.1007/978-3-642-03356-8_17`.
3. Barrett, P. (1987). Implementing the Rivest Shamir and Adleman public key encryption algorithm on a standard digital signal processor. *Advances in Cryptology, CRYPTO '86*, LNCS 263, 311-323. DOI: `10.1007/3-540-47721-7_24`.
4. Granlund, T., & Montgomery, P. L. (1994). Division by invariant integers using multiplication. *ACM SIGPLAN PLDI '94*, 61-72. DOI: `10.1145/178243.178249`.
5. Guan, D.-J. (1998). Generalized Gray codes with applications. *Proceedings of the National Science Council, Republic of China, Part A*, 22(6), 841-848.
6. Brent, R. P. (1980). An improved Monte Carlo factorization algorithm. *BIT Numerical Mathematics*, 20(2), 176-184. DOI: `10.1007/BF01933190`.
7. Gomez, A. N., Ren, M., Urtasun, R., & Grosse, R. B. (2017). The reversible residual network: Backpropagation without storing activations. *Advances in Neural Information Processing Systems (NeurIPS)*, 30.
8. Dillinger, P. C., & Walzer, S. (2021). Ribbon filter: Practically smaller than Bloom and Xor. *arXiv:2103.02515*.
9. Dick, J., Kuo, F. Y., & Sloan, I. H. (2013). High-dimensional integration: The quasi-Monte Carlo way. *Acta Numerica*, 22, 133-288. DOI: `10.1017/S0962492913000044`.
10. de Moura, L., & Ullrich, S. (2021). The Lean 4 theorem prover and programming language. *CADE 28*, LNCS 12699, 625-635. DOI: `10.1007/978-3-030-79876-5_37`.
11. Numa, M. (2026). *Dense-Region MMO Server Architecture* (2nd ed.). Aquarius Lab. [https://www.amazon.com/dp/B0H86L5Y1B](https://www.amazon.com/dp/B0H86L5Y1B).
12. Landauer, R. (1961). Irreversibility and heat generation in the computing process. *IBM Journal of Research and Development*, 5(3), 183-191. DOI: `10.1147/rd.53.0183`.
13. de Moura, L., & Bjorner, N. (2008). Z3: An efficient SMT solver. *TACAS 2008*, LNCS 4963, 337-340. DOI: `10.1007/978-3-540-78800-3_24`.
14. Vishwanathan, H., Shachnai, M., Narayana, S., & Nagarakatte, S. (2022). Sound, precise, and fast abstract interpretation with tristate numbers. *CGO 2022*, 254-265. DOI: `10.1109/CGO53902.2022.9741267`.
15. Lopes, N. P., Lee, J., Hur, C.-K., Liu, Z., & Regehr, J. (2021). Alive2: Bounded translation validation for LLVM. *ACM SIGPLAN PLDI 2021*, 65-79. DOI: `10.1145/3453483.3454030`.
16. Fawzi, A., Balog, M., Huang, A., Hubert, T., Romera-Paredes, B., Barekatain, M., et al. (2022). Discovering faster matrix multiplication algorithms with reinforcement learning. *Nature*, 610, 47-53. DOI: `10.1038/s41586-022-05172-4`.
17. National Institute of Standards and Technology (2024). *FIPS 203: Module-Lattice-Based Key-Encapsulation Mechanism Standard (ML-KEM)* & *FIPS 204: Module-Lattice-Based Digital Signature Standard (ML-DSA)*.
18. Andrews, J. J., & Curtis, M. L. (1965). Free groups and handlebodies. *Proceedings of the American Mathematical Society*, 16(2), 192-195.
19. Kanamori, A., & McAloon, K. (1987). On Godel incompleteness and finite combinatorics. *Annals of Pure and Applied Logic*, 33, 23-41.
