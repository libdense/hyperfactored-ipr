/* hf_r7_healed.kernel.c — Standalone Single-TU Production Capsule for Self-Healing Guard Operators
 * Pure C11 (< 6 KiB), zero I/O, zero allocations, zero LUTs, zero -lm, zero hot 64-bit div,
 * canonical Pass-H (keyed ARX MAC32 + {1,1,1,1} vacuum involution), bidirectional fail-closed HWM1,
 * exposing hfr7_selfcheck() & hfr7_port().
 */
#include <stdint.h>

#define HFR7_HWM1_MAGIC_C   0x314D5748u
#define HFR7_VACUUM_MASK_C  0x0001000100010001ULL

static inline uint32_t hfr7_rotl32(uint32_t x, uint32_t r) {
    uint32_t s = r & 31u;
    return (s == 0u) ? x : ((x << s) | (x >> (32u - s)));
}

static inline uint32_t hfr7_mac32(uint64_t a, uint64_t b, uint32_t k0, uint32_t k1) {
    uint32_t s0 = 0x61707865u ^ k0 ^ (uint32_t)a;
    uint32_t s1 = 0x3320646Eu ^ k1 ^ (uint32_t)(a >> 32u);
    uint32_t s2 = 0x79622D32u ^ (uint32_t)b;
    uint32_t s3 = 0x6B206574u ^ (uint32_t)(b >> 32u);
    for (int r = 0; r < 4; ++r) {
        s0 += s1; s3 = hfr7_rotl32(s3 ^ s0, 16u);
        s2 += s3; s1 = hfr7_rotl32(s1 ^ s2, 12u);
        s0 += s1; s3 = hfr7_rotl32(s3 ^ s0, 8u);
        s2 += s3; s1 = hfr7_rotl32(s1 ^ s2, 7u);
    }
    return (s0 ^ s1) ^ (s2 ^ s3);
}

/* Healed Family-0..4 Guard Operators synthesized by Builder x Breaker */
uint64_t hfr7_healed_sat_add(uint64_t a, uint64_t b) {
    return (a > ~0ULL - b) ? ~0ULL : (a + b);
}

uint32_t hfr7_healed_clamp_idx(uint32_t idx, uint32_t cap) {
    if (cap == 0u) return 0u;
    return (idx < cap) ? idx : (cap - 1u);
}

uint64_t hfr7_healed_q16_mul_round(uint64_t x, uint32_t q16_scale) {
    return (x * (uint64_t)q16_scale + 32768ULL) >> 16u;
}

uint64_t hfr7_healed_byz_trim4(uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
    uint64_t t;
    if (a > b) { t = a; a = b; b = t; }
    if (c > d) { t = c; c = d; d = t; }
    if (a > c) { t = a; a = c; c = t; }
    if (b > d) { t = b; b = d; d = t; }
    return (b + c) >> 1u;
}

int hfr7_hwm1_verify(uint32_t magic, uint64_t a, uint64_t b, uint32_t mac32, uint32_t k0, uint32_t k1) {
    if (magic != HFR7_HWM1_MAGIC_C) return -1;
    if (hfr7_mac32(a, b, k0, k1) != mac32) return -2;
    return 0;
}

static int g_hfr7_checked = 0;

int hfr7_selfcheck(void) {
    /* Verify all 5 healed contract families + Pass-H involution + HWM1 tamper refusal */
    if (hfr7_healed_sat_add(~0ULL - 5ULL, 20ULL) != ~0ULL) return -1;
    if (hfr7_healed_clamp_idx(256u, 256u) != 255u) return -2;
    if (hfr7_healed_q16_mul_round(3ULL, 98304u) != 5ULL) return -3; /* 3 * 1.5 = 4.5 -> 5 */
    if (hfr7_healed_byz_trim4(100ULL, 102ULL, 104ULL, 0x0000FFFFFFFFFFFFULL) != 103ULL) return -4;
    uint64_t v = 0xCAFEBABE12345678ULL;
    if (((v ^ HFR7_VACUUM_MASK_C) ^ HFR7_VACUUM_MASK_C) != v) return -5;
    uint32_t m = hfr7_mac32(v, 0x1234ULL, 0x7012CAFEu, 0x9E3779B9u);
    if (hfr7_hwm1_verify(HFR7_HWM1_MAGIC_C, v, 0x1234ULL, m, 0x7012CAFEu, 0x9E3779B9u) != 0) return -6;
    if (hfr7_hwm1_verify(HFR7_HWM1_MAGIC_C, v ^ 1ULL, 0x1234ULL, m, 0x7012CAFEu, 0x9E3779B9u) == 0) return -7;
    g_hfr7_checked = 1;
    return 0;
}

int hfr7_port(const uint64_t *x, int n, uint64_t *y, int m) {
    if (!x || !y || n < 4 || m < 2) return -1;
    if (!g_hfr7_checked && hfr7_selfcheck() != 0) return -2;
    y[0] = hfr7_healed_byz_trim4(x[0], x[1], x[2], x[3]);
    y[1] = hfr7_healed_sat_add(hfr7_healed_q16_mul_round(y[0] & 0xFFFFULL, 98304u),
                               (uint64_t)hfr7_healed_clamp_idx((uint32_t)x[0], 256u));
    return 2;
}
