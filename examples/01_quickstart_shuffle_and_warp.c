/* 01_quickstart_shuffle_and_warp.c — Quickstart: Bijective Shuffling & Priority-Weighted Sampling
 *
 * Demonstrates in ~60 lines:
 *   1. Zero-RAM bijective shuffling over a prime deck (N = 1,000,003) with O(1) inverse
 *   2. Priority-weighted sampling WITHOUT replacement over 100 Trillion (10^14) items (< 10 KiB RAM)
 *   3. Zero-copy N4+N2 priority branching & built-in IPR refinement with N5 XOR rollback
 *   4. Fail-closed HWM1 checkpointing with 1-bit tamper rejection
 */

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../include/softdeck.h"

int main(void) {
    const uint64_t K0 = 0x7012CAFE2026A5A5ULL;
    const uint64_t K1 = 0x9E3779B97F4A7C15ULL;

    /* 1. Prime-sized bijective shuffle (N = 1,000,003) in 64 bytes of stack RAM */
    SdDeck64 deck;
    sd_deck64_init(&deck, 1000003ULL, K0, K1);
    uint64_t item = sd_deck64_at(&deck, 42ULL);
    uint64_t back = sd_deck64_index_of(&deck, item);
    printf("[1] Prime Deck (N=1,000,003): draw(42) = %llu -> index_of() = %llu (exact=%s)\n",
           (unsigned long long)item, (unsigned long long)back, (back == 42ULL) ? "YES" : "NO");
    if (back != 42ULL) return 1;

    /* 2. 100-Trillion-item weighted sampling WITHOUT replacement (< 10 KiB RAM!) */
    const uint64_t caps[4] = {
        5000000000000ULL,  /* Bucket 0: 5T high-priority math/proofs */
        15000000000000ULL, /* Bucket 1: 15T systems code */
        30000000000000ULL, /* Bucket 2: 30T scientific papers */
        50000000000000ULL  /* Bucket 3: 50T general long-tail */
    };
    const double weights[4] = { 0.40, 0.30, 0.20, 0.10 };

    SdWarp warp;
    if (sd_warp_init_weights(&warp, 4u, caps, weights, 0.05, 100u, K0, K1) != 0) return 2;

    uint32_t bkt = 0u, bkt_inv = 0u;
    uint64_t drawn = sd_warp_draw(&warp, 1000000ULL, &bkt);
    uint64_t inv_u = sd_warp_index_of(&warp, drawn, &bkt_inv);
    printf("[2] 100T SoftWarp (%zu B): draw(1,000,000) = %llu (bkt %u) -> index_of() = %llu\n",
           sizeof(SdWarp), (unsigned long long)drawn, bkt, (unsigned long long)inv_u);
    if (inv_u != 1000000ULL || bkt != bkt_inv) return 3;

    /* 3. Built-in IPR priority refinement with transactional N5 XOR commit/unwind */
    SdN5Cavity n5;
    sd_n5_cavity_init(&n5);
    double best_score = 0.0;
    const double good_rewards[4] = { 0.95, 0.70, 0.30, 0.10 };
    const double bad_rewards[4]  = { 0.10, 0.10, 0.10, 0.10 };
    int r1 = sd_warp_ipr_step(&warp.n4, &warp.n2, &n5, good_rewards, 0.05, 100u, &best_score);
    int r2 = sd_warp_ipr_step(&warp.n4, &warp.n2, &n5, bad_rewards,  0.05, 100u, &best_score);
    printf("[3] Built-in IPR + N5 XOR: improve=%d (COMMIT), regress=%d (UNWIND, rollbacks=%u)\n",
           r1, r2, n5.rollbacks);
    if (r1 != 1 || r2 != 0 || n5.rollbacks != 1u) return 4;

    /* 4. Fail-closed HWM1 checkpoint + 1-bit tamper rejection */
    uint8_t frame[256];
    size_t flen = 0u;
    if (sd_hwm1_pack_warp(&warp, 1000001ULL, frame, sizeof(frame), &flen, K0, K1) != 0) return 5;
    frame[19] ^= 0x04u; /* Flip 1 bit */
    SdWarp tmp; uint64_t cur = 0ULL;
    int rejected = (sd_hwm1_unpack_warp(frame, flen, &tmp, &cur, K0, K1) != 0);
    printf("[4] HWM1 Checkpoint (%zu B): 1-bit tamper rejected = %s\n", flen, rejected ? "YES" : "NO");
    return rejected ? 0 : 6;
}
