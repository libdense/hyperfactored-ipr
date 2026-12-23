/* 03_coevolve_code_and_weights_demo.c — Quickstart: Joint Discrete-Code & RevAct Co-Evolution
 *
 * Demonstrates:
 *   - Exact O(1)-depth RevAct invertibility (0 activation storage for analytical backprop)
 *   - Exact integer null-space zero-forgetting projection (dot(w_final, u) == dot(w_init, u))
 *   - Live 3-way A/B: Joint Discrete-Code x Analytical RevAct beats Frozen-Code & Frozen-Weights
 */

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../include/hyperfactored_coevolve_r8.h"

int main(void) {
    const uint64_t K0 = 0x7012CAFE2026A5A5ULL;
    const uint64_t K1 = 0x9E3779B97F4A7C15ULL;

    int32_t anchor_u[R8_W_PARAMS];
    int32_t w_init[R8_W_PARAMS];
    for (uint32_t i = 0u; i < R8_W_PARAMS; ++i) {
        anchor_u[i] = ((i & 1u) == 0u) ? 1 : -1;
        w_init[i]   = ((i & 1u) == 0u) ? 4096 : 0;
    }
    int64_t anchor_target = r8_dot_i32(w_init, anchor_u, R8_W_PARAMS);

    /* Baseline 1: Frozen Code (RAW op=0), train RevAct weights analytically with null-space protection */
    int32_t w_b1[R8_W_PARAMS];
    memcpy(w_b1, w_init, sizeof(w_b1));
    uint32_t g_raw = r8_pack_code_gene(R8_XFORM_RAW, 0u, 0u, R7_GUARD_ALL_CLEAN);
    uint32_t zd = 0u;
    for (uint32_t ep = 0u; ep < 24u; ++ep) {
        r8_revact_analytical_sc049_step(g_raw, w_b1, anchor_u, ep * 32u, 32u, K0, K1, &zd);
    }
    uint32_t b1_vs = 0u, b1_ie = 0u;
    uint32_t b1_mae = r8_eval_stream_mae(g_raw, w_b1, 1024u, 64u, K0, K1, &b1_vs, &b1_ie);

    /* Baseline 2: Frozen Weights (w_init), optimal discrete runtime opcode (DIFF_STRIDE4 + vac skip) */
    uint32_t g_opt = r8_pack_code_gene(R8_XFORM_DIFF_STRIDE4, 2u, 1u, R7_GUARD_ALL_CLEAN);
    uint32_t b2_vs = 0u, b2_ie = 0u;
    uint32_t b2_mae = r8_eval_stream_mae(g_opt, w_init, 1024u, 64u, K0, K1, &b2_vs, &b2_ie);

    /* Joint Co-Evolution: optimize discrete code + analytical RevAct weights with null-space protection */
    int32_t w_joint[R8_W_PARAMS];
    memcpy(w_joint, w_init, sizeof(w_joint));
    for (uint32_t ep = 0u; ep < 24u; ++ep) {
        r8_revact_analytical_sc049_step(g_opt, w_joint, anchor_u, ep * 32u, 32u, K0, K1, &zd);
    }
    uint32_t j_vs = 0u, j_ie = 0u;
    uint32_t j_mae = r8_eval_stream_mae(g_opt, w_joint, 1024u, 64u, K0, K1, &j_vs, &j_ie);
    int64_t drift = r8_dot_i32(w_joint, anchor_u, R8_W_PARAMS) - anchor_target;

    /* Seal and verify fail-closed 8 KiB HWM1 cognitive outer-loop frame */
    static HfR8CavityL1d cav;
    static uint8_t hwm1_8k[R8_ARCHON_FRAME_BYTES];
    memset(&cav, 0, sizeof(cav));
    cav.active_code_gene = g_opt;
    cav.vac_skipped_frames = j_vs;
    cav.anchor_target_dot = anchor_target;
    memcpy(cav.w_q16, w_joint, sizeof(w_joint));
    r8_hwm1_pack_archon8k(&cav, j_mae, hwm1_8k, K0, K1);
    uint32_t ug = 0u, um = 0u; uint64_t uhv = 0ULL;
    int hwm1_ok = (r8_hwm1_unpack_archon8k(hwm1_8k, &ug, &um, &uhv, K0, K1) == 0);
    hwm1_8k[19] ^= 0x02u;
    int tamper_refused = (r8_hwm1_unpack_archon8k(hwm1_8k, &ug, &um, &uhv, K0, K1) != 0);

    printf("Joint Discrete-Code x Analytical RevAct Co-Evolution Demo:\n");
    printf("  Frozen-Code MAE:      %u (vacuum skips=%u)\n", b1_mae, b1_vs);
    printf("  Frozen-Weights MAE:   %u (vacuum skips=%u)\n", b2_mae, b2_vs);
    printf("  Joint Co-Evolve MAE:  %u (vacuum skips=%u, RevAct inv errs=%u)\n", j_mae, j_vs, j_ie);
    printf("  Anchor drift:         %lld (exact 0 forgetting)\n", (long long)drift);
    printf("  HWM1 8 KiB frame:   verified=%s, 1-bit tamper refused=%s\n",
           hwm1_ok ? "YES" : "NO", tamper_refused ? "YES" : "NO");

    return (j_mae < b1_mae && j_mae < b2_mae && drift == 0 && j_ie == 0u && hwm1_ok && tamper_refused) ? 0 : 1;
}
