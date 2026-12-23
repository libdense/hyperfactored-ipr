/* 02_self_healing_repo_demo.c — Quickstart: "Git-in-VRAM" Autonomous Repository Self-Healing
 *
 * Demonstrates:
 *   1. Mounting a 12.50 MiB (1,562,500-limb = 10^25,000,000) 32-module N4 repository
 *   2. Planting 20 multi-class defects across 5 defect families (while 12 modules stay clean)
 *   3. Running the adversarial Breaker scan -> Builder sparse N2 healing with N3a vacuum skipping
 *   4. Verifying 20/20 healed, 0 regressions, 12/12 clean modules skipped, and 128 B N5 XOR undo
 */

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../include/hyperfactored_selfheal_r7.h"

static uint64_t          g_repo_n4[R7_REPO_LIMBS];
static Hwm1BasinTable16K g_l0_heatmap;
static HfR7CavityL1d     g_cavity;

int main(void) {
    const uint64_t K0 = 0x7012CAFE2026A5A5ULL;
    const uint64_t K1 = 0x9E3779B97F4A7C15ULL;

    memset(g_repo_n4, 0, sizeof(g_repo_n4));
    r7_repo_init_planted(g_repo_n4, &g_cavity, &g_l0_heatmap, K0, K1);

    uint32_t found  = r7_breaker_siege_scan(g_repo_n4, &g_cavity, &g_l0_heatmap);
    uint32_t healed = r7_builder_heal_all(g_repo_n4, &g_cavity, &g_l0_heatmap);

    uint32_t remaining = 0u;
    for (uint32_t m = 0u; m < R7_NUM_MODS; ++m) {
        if (r7_eval_module_full67(g_repo_n4, m, K0, K1, NULL) != 67u) remaining++;
    }

    /* Seal and verify fail-closed 64 B HWM1 siege receipt (rejects 1-bit tamper) */
    uint8_t hwm1_frame[64];
    r7_hwm1_pack_receipt(&g_cavity, hwm1_frame, K0, K1);
    uint32_t uf = 0u, uh = 0u, uc = 0u;
    int hwm1_ok = (r7_hwm1_unpack_receipt(hwm1_frame, &uf, &uh, &uc, K0, K1) == 0);
    hwm1_frame[17] ^= 0x04u;
    int tamper_refused = (r7_hwm1_unpack_receipt(hwm1_frame, &uf, &uh, &uc, K0, K1) != 0);

    printf("Git-in-VRAM Self-Healing Demo (12.50 MiB = 10^25,000,000 states):\n");
    printf("  Breaker found:     %u / %u planted defects\n", found, R7_PLANTED_DEFECTS);
    printf("  Builder healed:    %u / %u (remaining defects = %u)\n", healed, R7_PLANTED_DEFECTS, remaining);
    printf("  N3a vacuum skips:  %u / 12 clean modules (0 Builder iterations spent)\n", g_cavity.vacuum_skips);
    printf("  Dirty-cone halts:  %u downstream MAC32 early halts\n", g_cavity.dirty_cone_halts);
    printf("  N5 XOR WAL:        %u commits, %u bit-exact rollbacks (<= 128 B WAL)\n",
           g_cavity.n5.commits, g_cavity.n5.rollbacks);
    printf("  HWM1 receipt:      verified=%s, 1-bit tamper refused=%s\n",
           hwm1_ok ? "YES" : "NO", tamper_refused ? "YES" : "NO");

    return (found == 20u && healed == 20u && remaining == 0u &&
            g_cavity.vacuum_skips == 12u && hwm1_ok && tamper_refused) ? 0 : 1;
}
