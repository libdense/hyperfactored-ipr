# Practical Use Cases

**Aquarius Lab, Merlin Numa**

Below are five direct engineering applications of **HyperFactored-IPR** and **`libsoftdeck`**, ordered from drop-in production libraries to research-grade systems.

---

## 1. Zero-RAM Trillion-Token ML DataLoaders (`libsoftdeck`)
**Problem:** Training foundation models across $10^{12}\text{–}10^{15}$ tokens with curriculum weights (e.g., 30% math, 25% code, 15% science, 5% long-tail web) usually requires sampling *with* replacement (causing duplicate over-training) or storing huge shuffle index tables.

**Solution:**
- Mount strata capacities and weights into `SoftWarp` (`< 10 KiB` RAM total).
- Draw exact batches without replacement (`warp.draw_batch(cursor, 256)`) and pause/resume mid-epoch with an authenticated ~150-byte `HWM1` frame (`warp.to_hwm1(cursor)`).
- Refine curriculum priorities online via `warp.ipr_step(bucket_rewards)` with automatic `N5` XOR rollback if validation loss regresses.
- See [`python/demo_ml_dataloader.py`](../python/demo_ml_dataloader.py) and [`examples/01_quickstart_shuffle_and_warp.c`](../examples/01_quickstart_shuffle_and_warp.c).

---

## 2. Zero-IPC Distributed Cluster & Multi-GPU Sharding
**Problem:** Partitioning a large simulation, fuzzing, or hyperparameter sweep across dozens or thousands of workers normally requires a central coordinator queue (Redis/MPI/RPC), creating network bottlenecks and single points of failure.

**Solution:**
- Every worker runs `sd_deck128_shard_at(&deck, node_id, n_nodes, local_u)` using only `(key0, key1, node_id, n_nodes)`.
- **0 bytes of inter-node IPC**, mathematically guaranteed zero overlap across $10^{34}+$ coordinates, and $O(1)$ provenance verification via `sd_deck128_index_of()`.
- See [`tests/test_softdeck_cluster.c`](../tests/test_softdeck_cluster.c).

---

## 3. Autonomous Bug-Hunting & Self-Healing Codebases
**Problem:** Automated program repair and fuzzing typically spawn slow compiler or container subprocesses per candidate patch and duplicate directory trees on disk.

**Solution:**
- Represent modular systems in typed, memory-safe IR inside one shared `12.5 MiB` `N4` slab.
- Run an adversarial `Breaker` fleet to synthesize failing boundary/Byzantine witnesses and heat the `16 KiB` L1d basin table, while a `Builder` fleet tests millions of sparse `N2` patches per second inside a dirty-cone VM. It commits only patches that pass full `67/67` checks with `0` regressions, and rewinds failed patches bit-exact via `<= 128 B` `N5` XOR deltas.
- See [`examples/02_self_healing_repo_demo.c`](../examples/02_self_healing_repo_demo.c).

---

## 4. Joint Runtime Code + Neural Weights Co-Evolution
**Problem:** Optimizing an AI inference or compression pipeline typically separates discrete systems work (transforms, quantization, sparsity thresholds) from continuous gradient descent, missing synergistic solutions that require adapting both simultaneously.

**Solution:**
- Store discrete runtime genes and Q16 `RevAct` weights inside one unified `< 160 MiB` slab.
- Co-evolve discrete front-end opcodes alongside **exact analytical `RevAct` gradients** (`0 B` activation tape) constrained by **orthogonal null-space projection** (`0` catastrophic forgetting on protected prior tasks).
- Track all non-dominated `(accuracy, throughput)` trade-offs inside the multi-objective Pareto archive.
- See [`examples/03_coevolve_code_and_weights_demo.c`](../examples/03_coevolve_code_and_weights_demo.c).

---

## 5. Browser, Edge & Embedded Deterministic Sampling (`wasm32` & Single-TU Capsules)
**Problem:** Game engines, client-side A/B experiments, telemetry pipelines, and embedded controllers need deterministic shuffling without heavy dependencies or dynamic memory allocation.

**Solution:**
- Drop in `wasm/softdeck.wasm` (`23.7 KiB`, **0 host imports**, identical output in browsers and Node.js) or any `< 6.5 KiB` single-TU C11 capsule in [`capsules/`](../capsules/) (`0` heap, `0` LUTs, `0` external libraries).
