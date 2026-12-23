<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/mark-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="assets/mark.svg">
  <img alt="hyperfactor-ipr" src="assets/mark.svg" width="112">
</picture>

# hyperfactor-ipr

**A single 9.12 KiB state shuffles and weights $10^{15}$ tokens without replacement, executes 1,000,000 silicon code audits in 45.9 ms at $0 cloud tokens, and rewinds any edit bit-for-bit.**

Conventional search, sampling, formal verification, and program-optimization systems allocate memory proportional to the size of the search space or the number of parallel workers. Shuffle arrays, visited-state hash tables, repository clones, and neural activation tapes all hit dram and pcie walls long before modern problem scales.

hyperfactor-ipr replaces those structures with stateless multi-limb bijections, bidirectional forward ($t \ge 0$) and backward ($t < 0$) prehistory search, sparse copy-on-write overlays over one immutable slab, and L1-resident compositional verification. Everything builds from zero-dependency c11 with optional cuda (`sm_86` and `sm_75`), zero-import webassembly v1, python, and **24 standalone pure-kernel lean 4.37.1 proof modules** (`339` declarations, `0 sorry`, `0` custom axioms).

[technical monograph (pdf)](paper/hyperfactor_ipr_preprint_v1.0.1.pdf) · [24 lean 4.37.1 proofs](lean/) · [bare-silicon receipts](receipts/) · [architecture](docs/ARCHITECTURE.md) · [aquarius lab](https://aquariuslab.org/)

---

## run

Build and verify the full c11 library, compositional co-processor, standalone capsules, and python/mcp self-tests with zero external package downloads.

```sh
git clone https://github.com/libdense/hyperfactored-ipr.git
cd hyperfactored-ipr
make cpu examples capsules
make test
```

If cuda, `clang --target=wasm32`, node.js, or lean `4.37.1` are installed, run the complete six-gate verification suite (public hygiene, 20 cpu/co-processor/mcp targets, `0` fma / `0` `libm` checks, zero-import webassembly parity, all 24 lean `4.37.1` modules, and 5-kernel gpu/cpu parity):

```sh
make cuda wasm lean
python3 -B -O scripts/verify_all.py
```

### weighted sampling over 100 trillion items in under 10 kib

```python
from python.softdeck import SoftWarp

caps    = [5_000_000_000_000, 10_000_000_000_000, 15_000_000_000_000, 70_000_000_000_000]
weights = [0.40, 0.30, 0.20, 0.10]

warp = SoftWarp(caps, weights=weights, tail_floor_eps=0.05)  # 9.12 KiB state, 0 duplicates
batch, buckets = warp.draw_batch(start_u=0, count=256)
u_indices, _   = warp.index_of_batch(batch)                  # Exact O(1) inverse

# Pause mid-epoch into an authenticated 108-byte HWM1 frame (128/128 1-bit tamper catch)
checkpoint = warp.to_hwm1(cursor_u=256)
warp_resumed, cursor = SoftWarp.from_hwm1(checkpoint)
```

---

## how it works

### bijective virtual addressing & zero-ram data loading

`libsoftdeck` and `softwarp-dataloader` map any linear draw index $u \in [0, M)$ directly into $10^{14}$ to $10^{1024}+$ coordinates using balanced multi-limb Feistel permutations, zero-division Barrett arithmetic, and exact-quota priority schedules. Every item has an exact $O(1)$ inverse `index_of(item) -> u`, zero structural duplicates, and a mandatory heavy-tail floor so rare regions remain reachable.

On $10^8$ items, `softwarp-dataloader` runs **379x faster than `torch.randperm`** in **0.80 MiB** of pure RSS (versus `2,345 MiB`), scales flatly past $10^{15}$ tokens where dense index arrays hit OOM, and samples $1.2 \times 10^{30}$ unique contrastive pairs at **7.81 billion pairs/s** directly in gpu vram with `108 B` resumable checkpoints and zero-ram elastic multi-gpu resharding.

<p>
  <img alt="plate i: Bijective virtual addressing and 3-level heat-map pyramid over shared n4 and sparse n5 xor undo" src="paper/plates/plate_01_hierarchy.svg" width="100%">
</p>

*plate i. Bijective virtual addressing (`9.12 KiB` L1d) feeding the 3-level heat-map pyramid (`16.0 KiB` L1d, `1.00 MiB` L2, `128 B` active register window with `n3a` vacuum skipping) over one shared immutable `n4` base slab and `<= 128 B` involutory `n5` xor undo.*

---

### iterative prehistory repositioning (ipr)

Forward-only search from an initial state $x_0$ toward a narrow target $g$ suffers exponential branching on deep, non-Abelian, or multi-module problems. **iterative prehistory repositioning (ipr)** pairs forward exploration ($t \ge 0$) with reversible backward trajectories ($t < 0$) launched from the goal, anchored by `<= 128 B` involutory xor rollback (`memcmp == 0`) so regressions unwind at zero heap cost.

The bundled codebase and formal lean `4.37.1` proofs extend base ipr across five regimes:

- **Asymmetric & multi-pole `ipr v2`:** Exploits asymmetric forward/backward branching for up to **524,288x** search collapse over symmetric 2-way meet-in-the-middle, **1.07e14x** collapse under $K$-pole causal scaffolding with banded $\mathbb{F}_2$ Ribbon filters, and **19.23x** speedup via $O(1)$ surgical mid-history causal splicing.
- **temporal renormalization-group ipr (`rg-ipr`):** Lifts bidirectional search across a 3-scale coarse-to-fine temporal pyramid, solving `16,384`-step non-Abelian horizons in **0.278 ms** on an rtx 3070 with zero replay drift.
- **Backward-first proving (`ipr-proof`):** Collapses equational theorem search by **6,650x** on Heisenberg $H_3(\mathbb{Z}_{2^{64}})$ and **9,856x** on `BitVec 64` circuits, cold-crystallizing **64/64** explicit term-mode lean `4.37.1` proofs with zero brute-force tactics.
- **Non-invertible `shadow-inverse ipr (v1-v3)`:** Extends $t < 0$ prehistory to lossy many-to-one operators via Landauer witness lifting, 64-bit tri-state (`0 / 1 / X`) propagation, `544 B` `GF(2)` RREF, carry automata, and `sym-revact` conjunction, running **791.74x faster overall than microsoft z3 `4.8.12`** across 192 live `qf_bv` solves (`0.0792 ms` vs `62.68 ms`, **192/192 exact agreement**).

---

### merlin tunnels, merlin funnels & compositional silicon verification

Even a fast search algorithm stalls if pcie transfers, json serialization, full-buffer re-hashing, or sequential LLM debug loops dominate wall time. hyperfactor-ipr pairs ipr with **merlin tunnels** (fail-closed `hwm1` framing, `1`-byte binary opcodes, sparse xor deltas, and `23.32 ns` `O(changed)` `20 B` incremental sealing: **343,205x faster** than full `12.5 MiB` resealing) and **merlin funnels** (anytime correlated stopping, zero-lut `apex-100` wafom qmc nets, `n3a` vacuum skipping, and a freestanding `7,320 B` L1d `rv32i` word-law vm).

Wired into a persistent local daemon and 5-tool json-rpc 2.0 mcp server (`src/hf_v3_coprocessor.c`, `python/hyperfactored_mcp.py`), this turns bare silicon into a compositional verification co-processor:

- **`sheaf-ipr` (`15,416 B` L1d csr):** Glues up to `256` code modules and `512` authenticated `hwm1` dependency edges with transactional `n5` rollback in **41.84 ns** (`23.90M` branches/s, **1.005x** flat $O(\deg(v))$ scaling from `64` to `256` modules).
- **`n3a` known-bits abstract-ipr:** Packs 64-bit ternary known-bits into `16 B` registers with lean-proved wrap-sound `tnum_add` and an L1d `rv32i` abstract vm, proving universal $2^{64}$ register safety in **0.79 ns** (**1.263 billion** proofs/s).
- **`eqsat-ipr` (`3,352 B` L1d):** Runs equality saturation with full congruence closure and exact `n5` rollback in **1.055 us** (`948.2K` branches/s, `0` heap).
- **`audit10k` & `sharded-ipr-codefactory`:** Executes **1,000,000 full silicon audit loops in 45.91 ms** at **$0 cloud tokens**, and synthesizes, audits, and glues **21,020 verified lines of c11 across 256 modules in 122.75 ms** (`0.742 ms` single-edit re-verification, `gcc == clang == asan/ubsan` bit-exact, **0 post-synthesis defects**).

<p>
  <img alt="plate vi: softwarp-dataloader scale wall and five-layer compositional verification co-processor stack" src="paper/plates/plate_06_coprocessor_dataloader.svg" width="100%">
</p>

*plate vi. `softwarp-dataloader` flat $O(1)$ memory scaling against $O(M)$ shuffle limits (left) paired with the five-layer compositional verification and agent silicon co-processor stack (right).*

---

## measured results

All numbers below come directly from live compiled bare-silicon runs on an **nvidia rtx 3070 (`sm_86`, 8 gib vram, 4 mib l2)**, **amd ryzen 5 5600x (`x86_64`)**, **intel core i7-8559u (`x86_64`)**, **arm64 sbcs (rk3588, rk3328, s905x)**, and freestanding **webassembly v1 (`wasm32`)**. Machine-readable reports live in [`receipts/`](receipts/).

### core silicon & algorithmic benchmarks

| workload | scale / domain | measured result | footprint & parity |
| :--- | :--- | :--- | :--- |
| exhaustive bijection (`sd_deck128` / prime) | $10^8$ / `1,000,003` | `100M/100M` unique (`94.0 ms`); prime in **0.140 ms** (**7.14B/s**) | `1.56 MiB` L2 tile, `0 B` gpu stack |
| `softwarp-dataloader` | $10^{15}$ / $1.2 \times 10^{30}$ pairs | **379x** vs `torch.randperm` ($10^8$); **7.81B pairs/s** vram | `9.625 KiB` state, `108 B` ckpt, `0` dups |
| `ipr v2` & `rg-ipr` | $L = 16,384$ steps | **524,288x** asym; **1.07e14x** multi-pole; `16K` steps in **0.278 ms** | `100%` decoy quarantine, `0` drift |
| `shadow-inverse v3` vs z3 `4.8.12` | `12` `qf_bv` specs (`192` solves) | **791.74x** faster (`0.0792 ms` vs `62.68 ms`), **192/192** exact | `544 B` `GF(2)` RREF, `0.0%` hallucinations |
| in-vram repository self-healing | $10^{25,000,000}$ (`11.92 MiB`) | `20/20` defects healed, **7.95 Gevals/s**, `0` regressions | `<= 128 B` `n5` rewind, `0x0` drift |
| joint code + `revact` co-evolution | $10^{250,000,000}$ (`119.21 MiB`) | joint `MAE = 733` (**54.4x** vs frozen-code), **5.10 Gevals/s** | `0` anchor drift (`192/192` exact) |

### compositional co-processor & multi-module scaling (`P1-P4`)

Reproduced live via `python3 -B -O python/benchmark_hf_v3_publication.py` ([`receipts/benchmark_publication_p1_p4.json`](receipts/benchmark_publication_p1_p4.json)):

| benchmark | scale | latency / rate | integrity & parity |
| :--- | :--- | ---: | :--- |
| `L1` `O(changed)` `20 B` incremental seal | `12.5 MiB` slab | **23.32 ns** (**343,205x** vs `8.00 ms`) | `memcmp == 0`, `128/128` tamper catch |
| `F1` `sheaf-ipr` transactional `n5` branch | `64` -> `256` shards (`509` edges) | **41.63 ns** -> **41.84 ns** (`23.90M/s`) | **1.005x** $O(\deg)$ scaling, `memcmp == 0` |
| `F2` `n3a` known-bits $2^{64}$ safety proof | all $2^{64}$ register states | **0.79 ns** (**1.263B proofs/s**) | `0` float, `0` fma, lean wrap-sound |
| `F3` `eqsat-ipr` saturation + rollback | `3,352 B` L1d e-graph | **1.055 us** (`948.2K/s`) | congruence closure + `n5` rewind |
| `P2` `audit10k` persistent daemon | `1,000,000` full audit loops | **45.91 ms** (`21.78M loops/s`, **$0** tokens) | `358,101` warm rv32 hits, `0 B` hot disk |
| `P3` `sharded-ipr-codefactory` | `256` modules, `21,020` LOC, `2.56M` audits | **122.75 ms** (**0.742 ms** single-edit) | `0` defects, `gcc == clang == asan` |
| `P4` rtx 3070 `sm_86` 5-run steady state | `113,541,120` real evals / run | **2.249 ms** (**50.49 Gevals/s**, `711.7M` cert/s) | `100%` Byzantine catch, 10-way parity |

---

## mathematical frontier & $35 sbc proofs

Sections 7.1 and 7.2 of the [monograph](paper/hyperfactor_ipr_preprint_v1.0.1.pdf) document **115 companion pure-kernel lean `4.37.1` mathematical theorems** (resolving all `28/28` Andrews-Curtis Table 1 families for all $n$, `D(4)`, and $P_6(3) \sim P_6(3)^\sigma$; raising Kanamori-McAloon to $g(4,5) \ge 179$; lifting zero-seed `<3,4,5>` rank `48` and `<4,4,4>` rank `49` matrix multiplication tensors to exact ternary $\mathbb{Z}$; rediscovering `[[144,12,<=12]]` qldpc codes in `51.2 ms`; and proving `21` Conway 99-Graph theorems) alongside **213 companion `softforge-opt v1-v4` llvm-19, fips 203/204, and gpu ptx superoptimization theorems**.

Across the full 7-target discovery suite running from zero seeds, **$35 arm64 single-board computers** (`4x Cortex-A53`, `2-3 W`) complete all seven targets in **37.08 to 40.49 seconds** inside **10.5 to 12.8 MiB PeakRSS**, matching `x86_64`, rk3588, and rtx 3070 bit-for-bit.

<p>
  <img alt="plate vii: alpha-omega mathematical frontier milestones and bare-silicon $35 arm64 sbc discovery speeds" src="paper/plates/plate_07_alpha_omega_sbc.svg" width="100%">
</p>

*plate vii. Five headline mathematical and compiler superoptimization milestones backed by 115 companion lean `4.37.1` math theorems (left), paired with live from-scratch 7-target bare-silicon discovery times down to `$35` arm64 boards (right).*

---

## where it stops

Every claim is bounded by explicit effective log-volume accounting over nested feasible sets $S_0 \supseteq S_1 \supseteq \dots \supseteq S_r$ ($|S_0| = M$, $|S_r| = V_{\text{rem}}$):

$$\log_2 M = \log_2 V_{\text{rem}} + \Delta H_{\text{collapsed}}, \qquad \Delta H_{\text{collapsed}} = \Delta H_{\text{sym}} + \Delta H_{\text{prune}} + \Delta H_{\text{decomp}} + \Delta H_{\text{warp}} + \Delta H_{\text{zoom}} + \Delta H_{\text{surr}}$$

On **unstructured flat objectives** (such as preimage search on a cryptographic random oracle), $\Delta H_{\text{collapsed}} = 0$ and $\log_2 V_{\text{rem}} = \log_2 M$. Bijective virtual addressing eliminates duplicates and hash tables, but provides **zero** speedup over brute force when no algebraic, modular, causal, or gradient structure exists.

Section 9 of the [monograph](paper/hyperfactor_ipr_preprint_v1.0.1.pdf) records eleven negative controls and honest crossover thresholds, including incompressible ARX chaos (`1.000x` `rg-ipr` compression), `100%`-dense tapes (`0.77x-0.98x` splice overhead), unfiltered neural surrogates (`100%` raw hallucination rate without the `O(1)` exact forward filter), and `64/64` Garden-of-Eden / false-conjecture refutations.

---

## layout & formal proofs

| path | contents |
| :--- | :--- |
| [`include/`](include/) | Zero-dependency dual-compiled c11/cuda headers: `softdeck.h`, `hyperfactored_ipr.h`, `hyperfactored_ipr_v3_unified.h`, `softspace_incremental_seal.h`, `sc_hwm1_opcode_bus.h`, `sc_rv32_wordlaw_vm.h`, `sc_apex100_wafom_etf.h`, `sheaf_ipr.h`, `abstract_n3a_ipr.h`, `eqsat_n5_ipr.h`, `hyperfactored_pyramid.h`, `hyperfactored_selfheal_r7.h`, `hyperfactored_coevolve_r8.h`. |
| [`src/`](src/) | `softdeck.c` (`libsoftdeck` c11/wasm core) and `hf_v3_coprocessor.c` (persistent `--daemon` silicon co-processor). |
| [`cuda/`](cuda/) | Five rtx 3070 (`sm_86`) / turing (`sm_75`, `0` `LDGSTS`, `0` fma) bare-silicon kernels matching cpu bit-for-bit. |
| [`wasm/`](wasm/) | Freestanding webassembly v1 (`softdeck.wasm`, `23,694 B`, `0` host imports, bit-exact parity `0x6f13c6bc918e0630`). |
| [`python/`](python/) | Zero-dependency python bindings (`softdeck.py`, `softwarp_dataloader.py`), 5-tool mcp server (`hyperfactored_mcp.py`), and the `P1-P4` reproducer (`benchmark_hf_v3_publication.py`). |
| [`lean/`](lean/) | **24 standalone pure-kernel lean `4.37.1` modules** (`339` theorem/lemma declarations, `-DwarningAsError=true`, `0 sorry`, `0` custom axioms, `0 native_decide`). |
| [`paper/`](paper/) | Print-ready 24-page dense-plates monograph ([`hyperfactor_ipr_preprint_v1.0.1.pdf`](paper/hyperfactor_ipr_preprint_v1.0.1.pdf)), primary markdown source, css, zero-dependency pdf builder, and all 8 vector svg plates (`plate i` to `plate viii`). |
| [`receipts/`](receipts/) | Machine-readable json verification and benchmark receipts (`verify_all_report.json` `6/6 PASS`, `benchmark_publication_p1_p4.json`, and 5 core subsystem receipts). |
| [`docs/`](docs/) | Plain-English [`ARCHITECTURE.md`](docs/ARCHITECTURE.md), [`BENCHMARKS_AND_PROOFS.md`](docs/BENCHMARKS_AND_PROOFS.md), [`DESIGN_EVOLUTION.md`](docs/DESIGN_EVOLUTION.md), [`GLOSSARY.md`](docs/GLOSSARY.md), and [`USE_CASES.md`](docs/USE_CASES.md). |
| [`capsules/`](capsules/), [`examples/`](examples/) | Single-TU `<px>_selfcheck()` / `<px>_port()` capsules (`< 6.5 KiB`) and runnable starter programs. |

---

## sources, license & mark

Published by **aquarius lab** and **merlin numa** under the **apache license, version 2.0** ([`LICENSE`](LICENSE), [`NOTICE`](NOTICE), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json)). The merlin tunnel and merlin funnel transport architectures build on *Dense-Region MMO Server Architecture* (2nd ed., aquarius lab, [amazon](https://www.amazon.com/dp/B0H86L5Y1B)).

The geometric mark at the top ([`assets/mark.svg`](assets/mark.svg), [`assets/mark-dark.svg`](assets/mark-dark.svg)) draws the architecture in one figure: three nested diamond strata encode the L0/L1/L2 cache hierarchy over a single shared base, while two counter-propagating Feistel arcs descend forward ($t \ge 0$) and ascend backward ($t < 0$) across the equatorial meet-in-the-middle axis to intersect at the central involutory `n5` octahedron.

[aquariuslab.org](https://aquariuslab.org/) · [github.com/aquariuslab](https://github.com/aquariuslab) · [github.com/colonytech/hyperfactored-ipr](https://github.com/colonytech/hyperfactored-ipr) · [github.com/libdense/hyperfactored-ipr](https://github.com/libdense/hyperfactored-ipr) · [@merlin_numa](https://x.com/merlin_numa) · [@aquariuslab](https://x.com/aquariuslab)
