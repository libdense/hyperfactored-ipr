# benchmarks & formal proofs ledger

**aquarius lab, merlin numa**

Every metric below comes from live compiled bare-silicon runs and is backed by machine-readable json verification reports in [`receipts/`](../receipts/) and companion archival receipts.

---

## 1. test hardware & compilers

- **gpu:** nvidia geforce rtx 3070 (`sm_86`, 46 SMs, 4 MiB L2, 8 GiB gddr6), plus cross-compiled turing (`sm_75`) cubin verification (`0` `LDGSTS` instructions).
- **x86_64 Hosts:** amd ryzen 5 5600x (6 physical cores, avx2) + intel core i7-8559u (`x86_64`).
- **arm64 Test Fleet (4 Nodes):** rockchip rk3588 (`aarch64`, cortex-a76 performance cores pinned) + 3x \$35 `aarch64` sbcs (rockchip rk3328 and 2x amlogic s905x cortex-a53 neon boards, `< 13 MiB` PeakRSS).
- **webassembly:** Freestanding `wasm32` (`clang --target=wasm32 -nostdlib -fno-builtin`, `0` host imports) executed under node.js.
- **Compilers & Prover:** `gcc -O3 -std=c11 -Wall -Wextra -Werror -ffp-contract=off`, `clang -O3`, `clang-19` / `opt-19` / `llvm-mca-19`, `asan/ubsan`, `nvcc --fmad=false -O3`, and `lean 4.37.1 -DwarningAsError=true`.

---

## 2. bare-silicon benchmark results

### a. `libsoftdeck` & `softwarp-dataloader`
Measured report is stored in [`receipts/benchmark_softdeck.json`](../receipts/benchmark_softdeck.json)

| Workload | Platform | Result | Notes |
| :--- | :--- | :--- | :--- |
| Exhaustive $10^8$ `sd_deck128` bijection | rtx 3070 (`sm_86`) | `100,000,000 / 100,000,000` unique (`0` dups, `0` inv errs) in `94.01 ms` | `1.56 MiB` L2-resident tiled bitset (`< 4 MiB` L2) |
| Exhaustive Prime `1,000,003` (`sd_deck64`) | rtx 3070 (`sm_86`) | `1,000,003 / 1,000,003` unique in **`0.140 ms`** | **`7.14B prime bijections/s`**, `0 B` stack |
| 1-Billion-Draw Weighted `sd_warp` ($10^{15}$) | rtx 3070 (`sm_86`) | `1,000,000,000` draws (`0` retries, `0` inv errs) | `sizeof(SdWarp) = 9,336 B`, `0` hot 64-bit div |
| `softwarp-dataloader` ($10^8$ vs pytorch/numpy) | ryzen 5 5600x (`6C`) | **`11.82 ms` (`84.58 M/s`, `379x` vs `torch.randperm`, `182x` vs `numpy`)** | `0.80 MiB` pure RSS vs `2,345 MiB`; `108 B` ckpt (`7.41Mx` smaller) |
| Zero-Copy gpu-Direct vram Sampling | rtx 3070 (`sm_86`) | **`7.12B indices/s`** ($10^{15}$) & **`7.81B unique pairs/s`** ($1.2 \times 10^{30}$) | `0 B` pcie transfer in hot draw loop, `6.60 KiB` pair state |
| Freestanding webassembly v1 | `wasm32` / node.js | `23,694 B` binary, **`0` imports**, bit-exact digest `0x6f13c6bc918e0630` | Matches cpu nodes bit-for-bit |

### b. program-scale self-healing, co-evolution, compositional verification & co-processor
Measured reports are stored in [`receipts/benchmark_selfheal.json`](../receipts/benchmark_selfheal.json), [`receipts/benchmark_coevolve.json`](../receipts/benchmark_coevolve.json), [`receipts/benchmark_unified.json`](../receipts/benchmark_unified.json), [`receipts/benchmark_coprocessor_f1_f5.json`](../receipts/benchmark_coprocessor_f1_f5.json), [`receipts/benchmark_publication_p1_p4.json`](../receipts/benchmark_publication_p1_p4.json)

| Engine | Scale & Footprint | Bare-Silicon Performance | Exact Invariants Verified |
| :--- | :--- | :--- | :--- |
| **In-vram Self-Healing** | $10^{25,000,000}$ (`11.92 MiB`) | **`112,560,000`** 67-pt probes in **`14.159 ms` (`7.950 Gevals/s`)** | `20/20` defects healed, `0` regressions, `<= 128 B` `n5` rewind |
| **Joint Code x `revact` Co-Evolution** | $10^{250,000,000}$ (`119.21 MiB`) | **`128,000,000`** evals in **`25.097 ms` (`5.100 Gevals/s`)** | Joint `MAE = 733` (`54.4x` vs Frozen-Code), **`0` anchor drift** |
| **Unified 4-Stage Pipeline** | Full Stack (`119.21 MiB`) | **`128,000,000`** evals in **`35.789 ms` (`3.577 Gevals/s`)** | Fail-closed `hwm1` handoff (`0xaa163924eea5237c`) |
| **O(changed) `20 B` Incremental Seal (`L1`)** | `12.5 MiB` `R7` Slab | **`23.32 ns`** vs `8.003 ms` full seal (**`343,205x` speedup**, `42.88M/s`) | `memcmp == 0` involution & full-slab equiv, `128/128` tamper catch |
| **Compositional Co-Processor (`P1-P4`, `F1-F5`)** | `1M` audits / `21,020` LOC / `113.5M` gpu | **`2.249 ms` (`50.494 Gevals/s` peak / `711.7M` cert/s)** gpu; **`45.91 ms`** `1M` `audit10k` loops (`$0`); **`0.79 ns`** $2^{64}$ proof; **`41.84 ns`** 256-sh sheaf (`1.005x` $O(\deg)$); **`122.75 ms`** `21,020` LOC (`0.742 ms` edit) | `15,416 B` L1d sheaf (`H^1 = 0`), `gcc == clang == asan` parity, `100%` Byzantine catch, `0` defects |

### c. cross-architecture bit-exact parity digests
Every digest below matches bit-for-bit across gpu, x86_64 (`gcc`, `clang`, `asan/ubsan`), and `aarch64` boards:

| Target | Bit-Exact Parity Digest |
| :--- | :---: |
| `libsoftdeck` ($10^{34}$ + $10^{15}$ `softwarp` 64K parity) | `0x545ea792c6bc2b46` |
| `libsoftdeck` (`wasm32` prime `1,000,003` + `hwm1` digest) | `0x6f13c6bc918e0630` |
| Self-Healing Engine (32-module repaired repo full-67 parity) | `0xa307b238599d2a51` |
| Co-Evolution Engine (Tier 2D joint code + `revact` weights parity) | `0xa51f3695b3dfd298` |
| Unified End-to-End Pipeline (full cross-tier grand parity) | `0xaa163924eea5237c` |
| Compositional Verification Grand Kernel (`F1-F5`, `100` tiles / `113.5M` evals) | `0xafed657aecc5aa31` |
| Compositional Verification 2-Tile arm64 sbc Parity (`2.27M` evals) | `0x3c6ca06aa698721d` |

---

## 3. lean 4.37.1 formal verification catalog (`0 sorry`, `0` custom axioms)

### 3.1 in-repository bundled modules (`24` modules, `339` declarations)
Every file in [`lean/`](../lean/) compiles live under `lean -DwarningAsError=true` with zero mathlib, zero `sorry`, zero `native_decide`, and zero custom axioms (enforced by `make lean` and `scripts/verify_all.py`):

| lean 4.37.1 Module (`lean/`) | Decls | Core Mathematical Guarantees Verified |
| :--- | :---: | :--- |
| `SoftDeckProofs.lean` | `19` | Multi-limb bijection, sub-box zoom provenance, exact-quota `softwarp` bijection, heavy-tail reachability, Barrett `mulhi`, cycle-walk, pass-h vacuum involution, `n3a` skip, `n5` xor rewind. |
| `SoftWarpDataLoaderProofs.lean` | `9` | Disjoint & exhaustive strided sharding, bit-exact mid-epoch resume, `n5` curriculum rollback, exact `reweight_remaining()`, elastic `world_size` resharding, $10^{30}+$ `SdDeck128` pair bijection. |
| `HyperFactoredProofs.lean` | `15` | Elastic $k$-limb Feistel bijection ($10^{34}$ to $10^{1024}+$), sub-box provenance, priority-stratified warp, heavy-tail bound, 1-subtract Barrett exactness. |
| `HyperFactoredPyramidProofs.lean` | `14` | Sparse `k_active <= 16` window bijection over `16,384`-limb slabs, sparse `n5` xor rewind, acyclic dirty-cone soundness. |
| `HyperFactoredSelfHealProofs.lean` | `11` | `1,562,500`-limb sparse xor rewind, zero-duplicate patch provenance, monotonic defect elimination with zero regression. |
| `HyperFactoredCoEvolveProofs.lean` | `4` | Exact `revact` coupling bijection, integer-scaled null-space orthogonality, strict 2D Pareto hypervolume monotonicity. |
| `HyperFactoredPhase2MasterProofs.lean` | `3` | End-to-end unified pipeline invariant preservation across bijectivity, defect drop, zero forgetting, and hypervolume. |
| `IPRv2AsymmetricProofs.lean` | `7` | Asymmetric $t < 0$ strict dominance ($b_-^2 < b_+$), balanced split bound, symmetry quotient compounding, flat-oracle phase transition. |
| `IPRv2MultiPoleProofs.lean` | `7` | $K$-pole segment concatenation, exponential scaffolding collapse, decoy pole `n5` unwind, Ribbon zero-false-negative soundness. |
| `IPRv2CausalSpliceProofs.lean` | `6` | $O(1)$ Prefix-xor mid-history edit, transitive dirty-cone causal splice bit-identity, sparse rollback involution, honest work bound. |
| `RgIprScaleCompositionProofs.lean` | `5` | Macro composition soundness, 3-scale pyramid refinement, axiom-free macro-involution, bad-macro `n5` unwind. |
| `RgIprHorizonCollapseProofs.lean` | `7` | Coarse horizon exponent collapse, 3-scale work dominance, asymmetric coarse compounding, incompressible-noise obstruction. |
| `RgIprIntervalSpliceProofs.lean` | `7` | Nested Prefix-xor interval edit, dirty-interval causal isolation, sparse rollback, exact work conservation. |
| `IprProofKernelSoundness.lean` | `9` | Bidirectional proof-collision soundness, asymmetric backward dominance, semantic counterexample refutation, canonical quotienting. |
| `IprProofLemmaPyramid.lean` | `6` | Derived macro-lemma pyramid, axiom-free bidirectional lemma symmetry, exponential lemma-horizon collapse, bad-lemma unwind. |
| `IprProofSpliceRepair.lean` | `6` | `O(1)` library digest splice, proof-DAG causal-cone soundness, sparse rollback, work conservation. |
| `IprProofSynthesizedTheorems.lean` | `109` | `64` cold-crystallized explicit term-mode proofs (`32` Heisenberg + `32` `BitVec 64`, `165` steps, zero brute-force tactics). |
| `ShadowInverseLandauerProofs.lean` | `8` | Lifted bijectivity, multi-step unwind, Landauer fiber cardinality bound, `BitVec 32` `SHR`/`AND`/`SAT_ADD`/`MUX` lifts. |
| `ShadowInverseSurrogateProofs.lean` | `8` | `O(1)` forward soundness, bridge validity, Garden-of-Eden zero false bridges, heavy-tail fiber reachability, `n5` involution. |
| `ShadowInverseV2SymbolicProofs.lean` | `9` | 64-bit tri-state `0/1/X` meet, backward `AND`/`SHR`/`XOR` completeness & contradiction emptiness, `2^u` wildcard cardinality. |
| `ShadowInverseV2AmortizedAndUnifiedProofs.lean` | `11` | Variable-width saturating-add witnesses, `revact` bijectivity, integer null-space orthogonality, poisoned-surrogate recovery, unified soundness. |
| `ShadowInverseV3RelationalAndConjunctionProofs.lean` | `16` | 64-bit Gray/xorshift/MBA identities, `GF(2)` affine fiber & coset completeness, Newton-Hensel doubling, carry automaton, `sym-revact` soundness, discrete pigeonhole Landauer lower bound. |
| `HyperFactoredCoreUnificationProofs.lean` | `7` | `O(changed)` incremental seal involution & full-slab equivalence, `rg-ipr` splice-seal commutation, axiom-free 18-op `hwm1` bus bijection, fleet conservation & Brent cycle escape. |
| `HyperFactoredFrontierProofs.lean` | `36` | `25` frontier theorems: `sheaf-ipr` local-to-global gluing, cocycle fault isolation, $O(\deg)$ csr equivalence, transactional `n5` rollback; `n3a` known-bits bitwise, shift, 3-ALU `absXorConst`, modulo-$2^{64}$ wrap-sound `tnum_add`, `rv32i` mem-safety, and backward $2^{64}$ safety; `eqsat-ipr` core & extended rules, congruence closure, `n5` rollback, and cost-monotone extraction. |

### 3.2 companion research archive lean 4.37.1 proofs (`328` additional theorems)
- **alpha-omega Mathematical Frontier (`115` pure-kernel lean `4.37.1` theorems across `14` modules):** Andrews-Curtis (`59` thms: `28/28` Table 1 families all-$n$, Conjectures `4.3`/`5.2`, `D(4)`, `P_6(3)`), Kanamori-McAloon $g(4,5) \ge 179$ (`6` thms), exact $\mathbb{F}_2$ and $\mathbb{Z}$-lifted FMM `<3,4,5>`, `<4,4,4>`, `<4,4,5>` + `[[144,12,<=12]]` bb-qldpc css orthogonality (`8` thms), Conway 99-Graph order-2 rigidity (`21` thms), and `8` Atlas closures (`20` thms).
- **`softforge-opt v1-v4` Superoptimization (`213` lean `4.37.1` theorems across `v1-v4`):** `38` branchless c11 micro-kernels (`v1`), `56` auto-emitted pure-kernel gpu discoveries (`v2`), `79` dual-tier fips 203/204 PQC + deep compositional proofs (`v3`), and `40` `Athanor` llvm-19 alive2 + bit-exact FP16x2 ptx dequantization proofs (`v4`).
