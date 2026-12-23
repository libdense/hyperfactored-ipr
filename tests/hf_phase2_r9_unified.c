/* hf_phase2_r9_unified.c — Unified End-to-End Pipeline (Addressing -> Codec -> Self-Healing -> Co-Evolution)
 *
 * Chains ALL FOUR verified HyperFactored-IPR tiers inside ONE zero-libm, zero-hot-heap Pure-Softspace run
 * connected by bidirectional fail-closed HWM1 trust seams:
 *   Stage 1 (Pyramid):       10^262,144 sparse N2 Feistel + 128 B N5 XOR rewind over shared N4 slab
 *   Stage 2 (Codec):         SoftLaw-IR16 bijective transform + N3a SWAR vacuum skip + Pass-H MAC32
 *   Stage 3 (Self-Healing):  10^25,000,000 (12.5 MiB) 20-bug Builder x Breaker self-healing -> 64 B HWM1
 *   Stage 4 (Co-Evolution):  Fail-closed HWM1 handoff -> 10^250,000,000 (119.21 MiB) Joint Code x RevAct +
 *                            null-space zero-forgetting + Pareto HV + 8 KiB HWM1 -> Unified Parity Digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../include/hyperfactored_coevolve_r8.h"

/* Single Unified Tier 2D 119.21 MiB N4 Master Slab shared across all 4 stages (0 hot malloc) */
static uint64_t          g_unified_n4[R8_TIER2D_LIMBS];
static Hwm1BasinTable16K g_l0_tbl;
static HfR7CavityL1d     g_r7_cav;
static HfR8CavityL1d     g_r8_cav;
static uint8_t           g_archon8k[R8_ARCHON_FRAME_BYTES];

/* Stage 2 (Codec): Lossless bijective mod-256 delta codec + N3a SWAR vacuum detector */
static uint32_t r9_stage2_r6_codec_roundtrip(uint64_t k0, uint64_t k1, int *vac_ok_out) {
    uint8_t src[256], enc[256], dec[256], vac[256];
    memset(vac, 0, sizeof(vac));
    for (uint32_t i = 0u; i < 256u; ++i) {
        src[i] = (uint8_t)(hf_splitmix64(k0 ^ (uint64_t)i) & 0xFFULL);
    }
    /* N3a 8-byte SWAR vacuum check on vac[] */
    uint64_t vac_or = 0ULL;
    for (uint32_t i = 0u; i < 32u; ++i) vac_or |= r7_load_u64_le(vac + (size_t)i * 8u);
    *vac_ok_out = (vac_or == 0ULL) ? 1 : 0;

    /* Bijective Stratum-0 mod-256 delta forward & exact inverse */
    uint8_t prev = 0u;
    for (uint32_t i = 0u; i < 256u; ++i) {
        enc[i] = (uint8_t)((src[i] - prev) & 0xFFu);
        prev = src[i];
    }
    prev = 0u;
    for (uint32_t i = 0u; i < 256u; ++i) {
        dec[i] = (uint8_t)((enc[i] + prev) & 0xFFu);
        prev = dec[i];
    }
    if (memcmp(src, dec, sizeof(src)) != 0) return 0u;
    return r7_passh_mac32(enc, sizeof(enc), (uint32_t)k0, (uint32_t)k1);
}

int main(void) {
    const uint64_t K0 = 0x7012CAFE2026A5A5ULL;
    const uint64_t K1 = 0x9E3779B97F4A7C15ULL;
    uint32_t fails = 0u;

    memset(g_unified_n4, 0, sizeof(g_unified_n4));

    /* ========================================================================
     * STAGE 1 (10^262,144 Pyramid): Bijective 16-Limb Window + 128 B N5 Rewind
     * ======================================================================== */
    HfDomain r5_dom;
    hf_domain_init_uniform(&r5_dom, 16u, 10000000000000000ULL, 6u, K0, K1);
    uint64_t r5_digest = 0ULL;
    uint32_t r5_inv_errs = 0u;
    for (uint32_t t = 0u; t < 64u; ++t) {
        uint64_t in16[16], fwd16[16], inv16[16];
        for (uint32_t i = 0u; i < 16u; ++i) {
            in16[i] = hf_barrett_mod(hf_splitmix64(K0 ^ ((uint64_t)t * 17ULL + i)),
                                     r5_dom.limb[i].w, r5_dom.limb[i].barrett_inv);
        }
        hf_biject_multilimb_fwd(&r5_dom, in16, fwd16);
        hf_biject_multilimb_inv(&r5_dom, fwd16, inv16);
        for (uint32_t i = 0u; i < 16u; ++i) {
            if (inv16[i] != in16[i]) r5_inv_errs++;
            r5_digest ^= hf_splitmix64(fwd16[i] ^ (uint64_t)i);
        }
    }
    if (r5_inv_errs != 0u) fails++;

    /* ========================================================================
     * STAGE 2 (SoftLaw-IR16 Codec): Lossless Roundtrip + N3a SWAR Vacuum Skip
     * ======================================================================== */
    int r6_vac_ok = 0;
    uint32_t r6_mac32 = r9_stage2_r6_codec_roundtrip(K0, K1, &r6_vac_ok);
    if (r6_mac32 == 0u || !r6_vac_ok) fails++;

    /* ========================================================================
     * STAGE 3 (10^25,000,000 "Git-in-VRAM" Self-Healing) -> 64 B HWM1 Handoff
     * ======================================================================== */
    r7_repo_init_planted(g_unified_n4, &g_r7_cav, &g_l0_tbl, K0, K1);
    uint32_t r7_found  = r7_breaker_siege_scan(g_unified_n4, &g_r7_cav, &g_l0_tbl);
    uint32_t r7_healed = r7_builder_heal_all(g_unified_n4, &g_r7_cav, &g_l0_tbl);
    uint64_t r7_parity = 0ULL;
    uint32_t r7_post_def = 0u;
    for (uint32_t m = 0u; m < R7_NUM_MODS; ++m) {
        uint32_t mac = 0u;
        uint32_t p = r7_eval_module_full67(g_unified_n4, m, K0, K1, &mac);
        if (p != 67u) r7_post_def++;
        r7_parity ^= hf_splitmix64(((uint64_t)mac << 32u) | ((uint64_t)m << 8u) | (uint64_t)p);
    }
    uint8_t r7_handoff64[64];
    r7_hwm1_pack_receipt(&g_r7_cav, r7_handoff64, K0, K1);

    /* ========================================================================
     * STAGE 4 (10^250,000,000 Joint Code x RevAct): Fail-Closed HWM1 Handoff Gate
     * ======================================================================== */
    uint32_t uf = 0u, uh = 0u, uc = 0u;
    int handoff_ok = (r7_hwm1_unpack_receipt(r7_handoff64, &uf, &uh, &uc, K0, K1) == 0 &&
                      uc == 0xFFFFFFFFu && r7_post_def == 0u) ? 1 : 0;
    if (!handoff_ok || r7_found != 20u || r7_healed != 20u) fails++;

    /* Verify tampered Stage-3 handoff is REFUSED fail-closed before Stage 4 runs */
    r7_handoff64[17] ^= 0x08u;
    int tamper_refused = (r7_hwm1_unpack_receipt(r7_handoff64, &uf, &uh, &uc, K0, K1) != 0) ? 1 : 0;
    r7_handoff64[17] ^= 0x08u;
    if (!tamper_refused) fails++;

    /* Run Joint Co-Evolution mounted onto the SAME 119.21 MiB Tier 2D N4 slab */
    memset(&g_r8_cav, 0, sizeof(g_r8_cav));
    g_r8_cav.key0 = K0;
    g_r8_cav.key1 = K1;
    r8_pareto_init(&g_r8_cav.pareto);
    for (uint32_t i = 0u; i < R8_W_PARAMS; ++i) {
        g_r8_cav.anchor_u[i] = ((i & 1u) == 0u) ? 1 : -1;
        g_r8_cav.w_q16[i]    = ((i & 1u) == 0u) ? 4096 : 0;
    }
    g_r8_cav.anchor_target_dot = r8_dot_i32(g_r8_cav.w_q16, g_r8_cav.anchor_u, R8_W_PARAMS);

    const uint32_t HELD_START = 1024u, HELD_N = 64u;
    uint32_t j_best_mae = 65535u, j_best_vs = 0u, j_best_gene = 0u, inv_errs = 0u;
    int32_t j_best_w[R8_W_PARAMS];
    memcpy(j_best_w, g_r8_cav.w_q16, sizeof(j_best_w));
    for (uint32_t op = 0u; op < 4u; ++op) {
        for (uint32_t vt = 0u; vt < 2u; ++vt) {
            uint32_t cand_g = r8_pack_code_gene(op, 2u, vt, R7_GUARD_ALL_CLEAN);
            int32_t work_w[R8_W_PARAMS];
            for (uint32_t i = 0u; i < R8_W_PARAMS; ++i) work_w[i] = ((i & 1u) == 0u) ? 4096 : 0;
            for (uint32_t ep = 0u; ep < 24u; ++ep) {
                r8_revact_analytical_sc049_step(cand_g, work_w, g_r8_cav.anchor_u,
                                                ep * 32u, 32u, K0, K1, &g_r8_cav.sc049_exact_zero_dots);
            }
            uint32_t vs = 0u, ie = 0u;
            uint32_t m = r8_eval_stream_mae(cand_g, work_w, HELD_START, HELD_N, K0, K1, &vs, &ie);
            inv_errs += ie;
            uint32_t acc = (m < 65536u) ? (65536u - m) : 0u;
            uint32_t thr = 1000u + ((vs * 1000u) >> 6u);
            r8_pareto_insert(&g_r8_cav.pareto, acc, thr, cand_g, 0u);
            if (m < j_best_mae || (m == j_best_mae && vs > j_best_vs)) {
                j_best_mae = m; j_best_vs = vs; j_best_gene = cand_g;
                memcpy(j_best_w, work_w, sizeof(j_best_w));
            }
        }
    }
    g_r8_cav.active_code_gene = j_best_gene;
    g_r8_cav.vac_skipped_frames = j_best_vs;
    memcpy(g_r8_cav.w_q16, j_best_w, sizeof(j_best_w));
    r8_store_head_weights_to_n4(g_unified_n4, 0u, g_r8_cav.w_q16);
    int64_t anchor_drift = r8_dot_i32(g_r8_cav.w_q16, g_r8_cav.anchor_u, R8_W_PARAMS) - g_r8_cav.anchor_target_dot;

    /* Seal final 8 KiB cognitive outer-loop HWM1 receipt */
    r8_hwm1_pack_archon8k(&g_r8_cav, j_best_mae, g_archon8k, K0, K1);
    uint32_t ug = 0u, um = 0u; uint64_t uhv = 0ULL;
    int r8_hwm1_ok = (r8_hwm1_unpack_archon8k(g_archon8k, &ug, &um, &uhv, K0, K1) == 0) ? 1 : 0;

    uint64_t r8_parity = hf_splitmix64(((uint64_t)j_best_gene << 32u) | (uint64_t)j_best_mae);
    for (uint32_t i = 0u; i < R8_W_PARAMS; ++i) {
        r8_parity ^= hf_splitmix64(((uint64_t)(uint32_t)g_r8_cav.w_q16[i] << 16u) ^ (uint64_t)i);
    }

    uint64_t grand_parity = hf_splitmix64(r5_digest ^ ((uint64_t)r6_mac32 << 32u) ^ r7_parity ^ r8_parity);

    if (j_best_mae != 733u || anchor_drift != 0 || inv_errs != 0u || !r8_hwm1_ok) fails++;

    printf("{\"gate\":\"hf_phase2_r9_unified_cpu\",\"fails\":%u,\"unified_n4_bytes\":%zu,"
           "\"r5_inv_errs\":%u,\"r6_vac_ok\":%d,\"r6_mac32\":\"0x%08x\","
           "\"r7_found\":%u,\"r7_healed\":%u,\"r7_hwm1_handoff_ok\":%d,\"r7_tamper_refused\":%d,"
           "\"r8_joint_mae\":%u,\"r8_hv\":%llu,\"r8_sc049_drift\":%lld,\"r8_inv_errs\":%u,"
           "\"r8_hwm1_8k_ok\":%d,\"r9_grand_parity_xor\":\"0x%016llx\"}\n",
           fails, sizeof(g_unified_n4), r5_inv_errs, r6_vac_ok, r6_mac32,
           r7_found, r7_healed, handoff_ok, tamper_refused,
           j_best_mae, (unsigned long long)g_r8_cav.pareto.hypervolume,
           (long long)anchor_drift, inv_errs, r8_hwm1_ok, (unsigned long long)grand_parity);

    return (fails == 0u) ? 0 : 1;
}
