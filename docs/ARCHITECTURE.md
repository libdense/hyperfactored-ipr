# Architecture Guide: HyperFactored-IPR

**Aquarius Lab, Merlin Numa**

This guide explains how **HyperFactored-IPR** scales zero-RAM bijective search, priority-weighted sampling, autonomous self-healing, and joint code+weights co-evolution from $10^{34}$ to $10^{250,000,000}+$ states on a single consumer GPU and compact ARM64 systems.

---

## 1. Core Architectural Principles

Traditional search engines and samplers allocate **per-item** or **per-worker** memory (index arrays, visited hash sets, repository copies, or neural activation tapes). HyperFactored-IPR eliminates this bottleneck through five hardware-aligned invariants:

1. **Bijective Algebra Instead of Hash Tables (`0` Duplicates, `O(1)` Inverse):** Every coordinate is computed directly from a linear index $u$ via balanced multi-limb Feistel networks and exact-quota bucket schedules, with no visited hash tables required.
2. **One Read-Only Master Slab (`N4`) Shared by Millions of Workers (`0 B` Copies):** All workers read one immutable base state (`128 KiB` in L2, `12.5 MiB` or `119.2 MiB` in VRAM) and express edits solely through compact register/L1d sparse overlays (`N2`).
3. **Instant Bit-Exact Undo via Involutory XOR (`N5`):** Because $A \oplus \Delta \oplus \Delta = A$ identically at the bit level, a `<= 128 B` XOR log rewinds a `119.2 MiB` repository or neural weight slab (`memcmp == 0`) in nanoseconds.
4. **True Vacuum Computation Skipping (`N3a`):** Empty buckets, frozen dimensions, clean modules, and quiet data frames carry a 2-bit vacuum state (`0`) and are jumped over via `ctz` bit-walking, executing **0 loop iterations** on inactive work.
5. **Fail-Closed Authenticated Wire Frames (`HWM1` + `Pass-H`):** Every checkpoint, GPU↔CPU boundary, and inter-stage handoff is wrapped in a compact binary frame authenticated with keyed ARX `MAC32` and `SipARX-64` (`128/128` 1-bit tamper refusal).

---

## 2. Elastic Scale Tiers ($10^{34} \to 10^{2,500,000,000}+$)

| Scale Tier | Virtual Space ($M$) | `10^16` Limbs ($k$) | Master `N4` Slab Size | Silicon Residence | Target Workload |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Core-128** | $10^{34}+$ | `2` | `16 B` | GPU Registers | Trillion-item shuffling, zero-IPC cluster sharding (`softdeck128`) |
| **Core-256** | $10^{256}$ | `16` | `128 B` | GPU Registers | Branchless microkernel / bijection / loop synthesis |
| **Core-1024** | $10^{1024}+$ | `64` | `512 B` | L1d Cache | Deep planning and multi-objective parameter genomes |
| **Tier 2A** | $10^{262,144}$ | `16,384` | `128 KiB` | GPU L2 (`3.1%`) | Complete codecs, lossless pipelines, small VMs |
| **Tier 2B–2C** | $10^{25,000,000}$ | `1,562,500` | `12.50 MiB` | VRAM (`< 160 MiB`) | Full 32-module software repositories (in-VRAM self-healing) |
| **Tier 2D** | $10^{250,000,000}$ | `15,625,000` | `119.21 MiB` | VRAM (`< 160 MiB`) | Joint discrete runtime code + `28.1M` Q16 `RevAct` weights |
| **Tier 2E** | $10^{2,500,000,000}+$ | `156M+` | `<= 16 KiB` hot slab | Lazy Zeckendorf | Ultra-sparse multi-repo or high-dimensional parameter spaces (`0 B` vacuum) |

---

## 3. Multi-Level Heat-Map Pyramid

At `16,384` to `15.6M` limbs, permuting every limb per candidate would spill L1/L2 caches and waste compute on clean modules. Instead, HyperFactored-IPR directs active register compute through a 3-level pyramid:

```mermaid
flowchart TD
    L0["Level 0: 16.0 KiB L1d (Hwm1BasinTable16K)\n16,384 Sector Bytes: [2b N3a trit | 3b defect/loss heat | 3b coupling flux]"] --> L1
    L1["Level 1: 1.00 MiB L2 (HfPyrLevel1Table1M)\n1,048,576 Sub-Sectors + Dirty Dependency Cones + Cached Port MAC32s"] --> L2
    L2["Level 2: 128 B Registers (k_active <= 16 Sparse N2 Window)\nZero-Duplicate Balanced Feistel + Reflected Gray-Code + <= 128 B N5 XOR WAL"] --> N4
    N4["Shared Immutable N4 Master Slab (128 KiB L2 -> 12.5 MiB -> 119.2 MiB VRAM)\n0 B Per-Worker Copies | Untouched Sectors Stay N3a = 0 (VACUUM)"]
```

- **Global Provenance:** Proved in Lean 4 (`n2_surgical_patch_bijective_provenance`), permuting any `k_active <= 16` distinct limbs over an immutable `N4` slab preserves exact injectivity into the full $10^{25,000,000}\text{–}10^{250,000,000}$ space.
- **Dirty-Cone Memoization:** Every module caches the keyed ARX `MAC32` digest of its last verified output. When an `N2` patch modifies module `m`, downstream modules re-run **only** if their upstream digest changed, halting immediately once outputs stabilize.

---

## 4. `libsoftdeck`: Zero-RAM Weighted Sampling Without Replacement

Weighted sampling without replacement (`softwarp`) uses a **Two-Stage Exact Bijection** ([`include/softdeck.h`](../include/softdeck.h)):

1. **Stage 1: Exact-Quota Interleaved Bucket Schedule (`O(log B)`):**
   - Each non-empty bucket $b$ with capacity $c_b$ receives an integer quota $q_b \ge 1$ per epoch (enforcing a strict heavy-tail exploration floor $\epsilon_{\text{floor}} \ge 5\%$).
   - Exhaustion epochs $e_b = \lfloor c_b / q_b \rfloor$ are sorted into milestone segments. Binary search locates the exact epoch in $O(\log B)$, and per-segment active bitmasks (`ev_active_mask` / `ev_mid_mask`) walk **only** non-exhausted buckets via `ctz64` (`N3a` vacuum skipping).
   - Both `draw(u)` and `index_of(item)` use precomputed 1-subtract Barrett multiply-high reciprocals (`ev_stride_inv`, `quota_inv`), keeping **zero 64-bit hardware division in all hot loops**.
2. **Stage 2: Intra-Bucket Exact Bijection (`0` Retries on Smooth Capacities):**
   - Smooth algebraic factoring (`N6`) splits $c_b = 2^a \cdot 3^b \cdot 5^c \cdot 7^d \cdot r$ into a balanced product $A \times B = c_b$ (e.g., $62.5\text{T} = 7{,}812{,}500 \times 8{,}000{,}000$), enabling 0-retry balanced Feistel shuffling.
   - True primes (e.g., `65,537`, `1,000,003`) use exact power-of-2 cycle-walking Feistel (proved bijective in `SoftDeckProofs.lean`).
3. **Zero-Cost IPR Branching (`N4 + N2`):**
   - Immutable bucket geometry (`SdWarpBaseN4`, `<= 4.5 KiB`) is decoupled from mutable priority schedules (`SdWarpSchedN2` and `272 B` `SdWarpDeltaN2` sparse XOR overlays), allowing 50+ speculative priority branches to coexist inside `16 KiB` L1d with `0 B` base duplication and `0` re-factoring.

---

## 5. In-VRAM Autonomous Self-Healing ($10^{25,000,000}$)

In [`include/hyperfactored_selfheal_r7.h`](../include/hyperfactored_selfheal_r7.h), a 32-module typed repository (`1,562,500` limbs = `12.50 MiB`) resides in VRAM with 20 planted defects across 5 defect families (`OVERFLOW`, `OOB_BOUNDS`, `STATE_CORRUPT`, `PRECISION_CLIFF`, `CYCLE_BYZANTINE`):

```mermaid
sequenceDiagram
    participant N4 as Shared 12.5 MiB N4 Repo
    participant B as Adversarial Breaker (<= 5%)
    participant L0 as 16 KiB L0 Heat-Map
    participant U as Surgical Builder (>= 95%)
    participant N5 as <= 128 B N5 XOR WAL

    B->>N4: Probe 32 modules (64-pt quasi-Monte Carlo + 3 negative controls)
    B->>L0: Heat defective sectors (N3a=ACTIVE); mark clean modules N3a=VACUUM
    U->>L0: Walk ONLY ACTIVE bits via ctz32 (skip 12 clean modules at 0 FLOPs)
    U->>N5: Begin sparse N2 patch (record <= 128 B XOR delta, check Brent cycle ring)
    U->>N4: Run full 67/67 re-certification + dirty-cone downstream MAC32 check
    alt Passes 67/67 AND 0 regressions
        U->>N5: Commit (monotonic defect drop) -> mark N3a=CERTIFIED
    else Fails OR regresses
        U->>N5: Involutory XOR Rollback (12.5 MiB restored memcmp == 0)
    end
```

---

## 6. Joint Discrete-Code + Analytical `RevAct` Co-Evolution ($10^{250,000,000}$)

In [`include/hyperfactored_coevolve_r8.h`](../include/hyperfactored_coevolve_r8.h), a unified `119.21 MiB` (`< 160 MiB` VRAM cap) Tier 2D slab holds:
- **Discrete Code Partition (`12.50 MiB`):** Runtime feature transforms, strides, vacuum thresholds, and safety guards optimized via zero-duplicate sparse search.
- **Continuous Weight Partition (`106.71 MiB`):** `28.1M` Q16 fixed-point weights trained via **exact analytical reverse-mode gradients** through invertible **`RevAct` coupling layers**:
  $$y_1 = x_1 + F(x_2; W_1), \quad y_2 = x_2 + G(y_1; W_2)$$
  Because $x_2 = y_2 - G(y_1; W_2)$ and $x_1 = y_1 - F(x_2; W_1)$ hold bit-identically in integer Q16, backpropagation requires **`0 B` of stored activations**.
- **Exact Orthogonal Null-Space Zero-Forgetting:** Every analytical weight gradient $g$ is projected orthogonally against protected anchor task directions $u$:
  $$g_\perp = \|u\|^2 g - \langle g, u \rangle u \implies \langle g_\perp, u \rangle = 0$$
  guaranteeing **`0` drift on protected prior tasks** while co-evolving discrete code and weights to strictly dominate both Frozen-Code and Frozen-Weights baselines on the multi-objective Pareto frontier.
