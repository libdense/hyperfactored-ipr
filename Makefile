# HyperFactored-IPR - Self-Contained Build & Verification Makefile
# Works out of the box on Linux/macOS with just `gcc` (`make cpu examples capsules test`).
# Optional targets (`cuda`, `wasm`, `lean`, `clang`, `asan`) activate when tools are present.

CC         ?= gcc
CLANG      ?= clang
NVCC       ?= nvcc
NVCC_CCBIN ?= $(shell command -v clang-14 >/dev/null 2>&1 && echo "-ccbin clang-14")
LEAN       ?= lean
CFLAGS     := -O3 -std=c11 -Wall -Wextra -Werror -ffp-contract=off -Iinclude
CUDA_ARCH  ?= sm_86

.PHONY: all cpu lib examples capsules cuda wasm lean test clean

all: cpu examples capsules

lib: bin/libsoftdeck.so bin/libsoftdeck.a

bin/libsoftdeck.so: src/softdeck.c include/softdeck.h
	@mkdir -p bin
	$(CC) $(CFLAGS) -fPIC -shared src/softdeck.c -o $@

bin/libsoftdeck.a: src/softdeck.c include/softdeck.h
	@mkdir -p bin
	$(CC) $(CFLAGS) -fPIC -c src/softdeck.c -o bin/softdeck.o
	ar rcs $@ bin/softdeck.o

cpu: lib \
	bin/test_softdeck_unit \
	bin/test_softdeck_cluster \
	bin/hf_r5_pyramid_audit \
	bin/hf_r7_selfheal_cpu \
	bin/hf_r8_coevolve_cpu \
	bin/hf_phase2_r9_unified \
	bin/hf_v3_coprocessor \
	bin/hf_v3_f1_f5_parity \
	bin/hf_v3_publication_bench

bin/test_softdeck_unit: tests/test_softdeck_unit.c include/softdeck.h
	@mkdir -p bin
	$(CC) $(CFLAGS) tests/test_softdeck_unit.c -o $@

bin/test_softdeck_cluster: tests/test_softdeck_cluster.c include/softdeck.h
	@mkdir -p bin
	$(CC) $(CFLAGS) tests/test_softdeck_cluster.c -o $@

bin/hf_r5_pyramid_audit: tests/hf_r5_pyramid_audit.c include/hyperfactored_pyramid.h include/hyperfactored_ipr.h
	@mkdir -p bin
	$(CC) $(CFLAGS) tests/hf_r5_pyramid_audit.c -o $@

bin/hf_r7_selfheal_cpu: tests/hf_r7_selfheal_cpu.c include/hyperfactored_selfheal_r7.h include/hyperfactored_pyramid.h include/hyperfactored_ipr.h
	@mkdir -p bin
	$(CC) $(CFLAGS) tests/hf_r7_selfheal_cpu.c -o $@

bin/hf_r8_coevolve_cpu: tests/hf_r8_coevolve_cpu.c include/hyperfactored_coevolve_r8.h include/hyperfactored_selfheal_r7.h include/hyperfactored_pyramid.h include/hyperfactored_ipr.h
	@mkdir -p bin
	$(CC) $(CFLAGS) tests/hf_r8_coevolve_cpu.c -o $@

bin/hf_phase2_r9_unified: tests/hf_phase2_r9_unified.c include/hyperfactored_coevolve_r8.h include/hyperfactored_selfheal_r7.h include/hyperfactored_pyramid.h include/hyperfactored_ipr.h
	@mkdir -p bin
	$(CC) $(CFLAGS) tests/hf_phase2_r9_unified.c -o $@

bin/hf_v3_coprocessor: src/hf_v3_coprocessor.c include/sheaf_ipr.h include/abstract_n3a_ipr.h include/eqsat_n5_ipr.h include/softspace_incremental_seal.h include/sc_rv32_wordlaw_vm.h include/sc_hwm1_opcode_bus.h include/sc_apex100_wafom_etf.h
	@mkdir -p bin
	$(CC) $(CFLAGS) src/hf_v3_coprocessor.c -o $@

bin/hf_v3_f1_f5_parity: tests/hf_v3_f1_f5_parity.c include/sheaf_ipr.h include/abstract_n3a_ipr.h include/eqsat_n5_ipr.h include/sc_hwm1_opcode_bus.h include/sc_apex100_wafom_etf.h
	@mkdir -p bin
	$(CC) $(CFLAGS) -fopenmp tests/hf_v3_f1_f5_parity.c -o $@

bin/hf_v3_publication_bench: tests/hf_v3_publication_bench.c include/softspace_incremental_seal.h include/sheaf_ipr.h include/abstract_n3a_ipr.h include/eqsat_n5_ipr.h
	@mkdir -p bin
	$(CC) $(CFLAGS) tests/hf_v3_publication_bench.c -o $@

examples: bin/ex01_shuffle_and_warp bin/ex02_self_healing_repo bin/ex03_coevolve_code_weights

bin/ex01_shuffle_and_warp: examples/01_quickstart_shuffle_and_warp.c include/softdeck.h
	@mkdir -p bin
	$(CC) $(CFLAGS) examples/01_quickstart_shuffle_and_warp.c -o $@

bin/ex02_self_healing_repo: examples/02_self_healing_repo_demo.c include/hyperfactored_selfheal_r7.h include/hyperfactored_pyramid.h include/hyperfactored_ipr.h
	@mkdir -p bin
	$(CC) $(CFLAGS) examples/02_self_healing_repo_demo.c -o $@

bin/ex03_coevolve_code_weights: examples/03_coevolve_code_and_weights_demo.c include/hyperfactored_coevolve_r8.h include/hyperfactored_selfheal_r7.h include/hyperfactored_pyramid.h include/hyperfactored_ipr.h
	@mkdir -p bin
	$(CC) $(CFLAGS) examples/03_coevolve_code_and_weights_demo.c -o $@

capsules: bin/cap_sd_softdeck bin/cap_hf_r7_healed bin/cap_hf_r8_coevolve

bin/cap_sd_softdeck: capsules/sd_softdeck.kernel.c capsules/sd_softdeck.harness.c
	@mkdir -p bin
	$(CC) $(CFLAGS) capsules/sd_softdeck.kernel.c capsules/sd_softdeck.harness.c -lm -o $@

bin/cap_hf_r7_healed: capsules/hf_r7_healed.kernel.c capsules/hf_r7_healed.harness.c
	@mkdir -p bin
	$(CC) $(CFLAGS) capsules/hf_r7_healed.kernel.c capsules/hf_r7_healed.harness.c -o $@

bin/cap_hf_r8_coevolve: capsules/hf_r8_coevolve.kernel.c capsules/hf_r8_coevolve.harness.c
	@mkdir -p bin
	$(CC) $(CFLAGS) capsules/hf_r8_coevolve.kernel.c capsules/hf_r8_coevolve.harness.c -o $@

cuda: bin/softdeck_gpu_sm86 bin/swarmchamber_selfheal_r7_sm86 bin/swarmchamber_coevolve_r8_sm86 bin/swarmchamber_phase2_r9_unified_sm86 bin/hyperfactored_v3_f1_f5_sm86

bin/softdeck_gpu_sm86: cuda/softdeck_gpu_sm86.cu include/softdeck.h
	@mkdir -p bin
	$(NVCC) $(NVCC_CCBIN) -arch=$(CUDA_ARCH) --fmad=false -O3 -Iinclude $< -o $@

bin/swarmchamber_selfheal_r7_sm86: cuda/swarmchamber_selfheal_r7_sm86.cu include/hyperfactored_selfheal_r7.h
	@mkdir -p bin
	$(NVCC) $(NVCC_CCBIN) -arch=$(CUDA_ARCH) --fmad=false -O3 -Iinclude $< -o $@

bin/swarmchamber_coevolve_r8_sm86: cuda/swarmchamber_coevolve_r8_sm86.cu include/hyperfactored_coevolve_r8.h
	@mkdir -p bin
	$(NVCC) $(NVCC_CCBIN) -arch=$(CUDA_ARCH) --fmad=false -O3 -Iinclude $< -o $@

bin/swarmchamber_phase2_r9_unified_sm86: cuda/swarmchamber_phase2_r9_unified_sm86.cu include/hyperfactored_coevolve_r8.h
	@mkdir -p bin
	$(NVCC) $(NVCC_CCBIN) -arch=$(CUDA_ARCH) --fmad=false -O3 -Iinclude $< -o $@

bin/hyperfactored_v3_f1_f5_sm86: cuda/hyperfactored_v3_f1_f5_sm86.cu include/sheaf_ipr.h include/abstract_n3a_ipr.h include/eqsat_n5_ipr.h
	@mkdir -p bin
	$(NVCC) $(NVCC_CCBIN) -arch=$(CUDA_ARCH) --fmad=false -O3 -Iinclude $< -o $@

wasm: wasm/softdeck.wasm

wasm/softdeck.wasm: src/softdeck.c include/softdeck.h
	@mkdir -p wasm
	$(CLANG) --target=wasm32 -nostdlib $(CFLAGS) -Wl,--no-entry -Wl,--export-dynamic src/softdeck.c -o $@

lean:
	@for f in lean/*.lean; do echo "Verifying $$f ..."; $(LEAN) -DwarningAsError=true "$$f" || exit 1; done

test: cpu examples capsules
	./bin/test_softdeck_unit
	./bin/test_softdeck_cluster --node 0 --nodes 6 --draws 4096
	./bin/hf_r5_pyramid_audit
	./bin/hf_r7_selfheal_cpu
	./bin/hf_r8_coevolve_cpu
	./bin/hf_phase2_r9_unified
	./bin/hf_v3_coprocessor audit10k 10000 0x53434635
	./bin/hf_v3_coprocessor abstract_prove
	./bin/hf_v3_coprocessor splice_verify 64 32
	./bin/hf_v3_coprocessor superopt_crystal
	./bin/hf_v3_f1_f5_parity 2
	./bin/hf_v3_publication_bench
	./bin/cap_sd_softdeck
	./bin/cap_hf_r7_healed
	./bin/cap_hf_r8_coevolve
	./bin/ex01_shuffle_and_warp
	./bin/ex02_self_healing_repo
	./bin/ex03_coevolve_code_weights
	python3 -B -O python/demo_ml_dataloader.py
	python3 -B -O python/hyperfactored_mcp.py --selftest

clean:
	rm -rf bin
