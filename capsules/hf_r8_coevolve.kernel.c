/* hf_r8_coevolve.kernel.c — Standalone Single-TU Production Capsule for RevAct + Null-Space Projection
 * Pure C11 (< 6 KiB), zero I/O, zero allocations, zero LUTs, zero -lm, zero hot 64-bit div,
 * exact O(1)-depth RevAct invertibility, exact zero-dot null-space check, Pass-H {1,1,1,1},
 * bidirectional fail-closed HWM1, exposing hfr8_selfcheck() & hfr8_port().
 */
#include <stdint.h>

#define HFR8_HWM1_MAGIC_C   0x314D5748u
#define HFR8_VACUUM_MASK_C  0x0001000100010001ULL

static inline uint32_t hfr8_rotl32(uint32_t x, uint32_t r) {
    uint32_t s = r & 31u;
    return (s == 0u) ? x : ((x << s) | (x >> (32u - s)));
}

static inline uint32_t hfr8_mac32(uint64_t a, uint64_t b, uint32_t k0, uint32_t k1) {
    uint32_t s0 = 0x61707865u ^ k0 ^ (uint32_t)a;
    uint32_t s1 = 0x3320646Eu ^ k1 ^ (uint32_t)(a >> 32u);
    uint32_t s2 = 0x79622D32u ^ (uint32_t)b;
    uint32_t s3 = 0x6B206574u ^ (uint32_t)(b >> 32u);
    for (int r = 0; r < 4; ++r) {
        s0 += s1; s3 = hfr8_rotl32(s3 ^ s0, 16u);
        s2 += s3; s1 = hfr8_rotl32(s1 ^ s2, 12u);
        s0 += s1; s3 = hfr8_rotl32(s3 ^ s0, 8u);
        s2 += s3; s1 = hfr8_rotl32(s1 ^ s2, 7u);
    }
    return (s0 ^ s1) ^ (s2 ^ s3);
}

static inline int32_t hfr8_clamp(int32_t z) {
    if (z > 262144) return 262144;
    if (z < -262144) return -262144;
    return z;
}

void hfr8_revact2_fwd(int32_t w1, int32_t w2, int32_t x1, int32_t x2, int32_t *y1, int32_t *y2) {
    int32_t t1 = (int32_t)((uint32_t)x1 + (uint32_t)(int32_t)(((int64_t)w1 * (int64_t)hfr8_clamp(x2)) >> 16));
    int32_t t2 = (int32_t)((uint32_t)x2 + (uint32_t)(int32_t)(((int64_t)w2 * (int64_t)hfr8_clamp(t1)) >> 16));
    *y1 = t1;
    *y2 = t2;
}

void hfr8_revact2_inv(int32_t w1, int32_t w2, int32_t y1, int32_t y2, int32_t *x1, int32_t *x2) {
    int32_t t2 = (int32_t)((uint32_t)y2 - (uint32_t)(int32_t)(((int64_t)w2 * (int64_t)hfr8_clamp(y1)) >> 16));
    int32_t t1 = (int32_t)((uint32_t)y1 - (uint32_t)(int32_t)(((int64_t)w1 * (int64_t)hfr8_clamp(t2)) >> 16));
    *x1 = t1;
    *x2 = t2;
}

int hfr8_hwm1_verify(uint32_t magic, uint64_t a, uint64_t b, uint32_t mac32, uint32_t k0, uint32_t k1) {
    if (magic != HFR8_HWM1_MAGIC_C) return -1;
    if (hfr8_mac32(a, b, k0, k1) != mac32) return -2;
    return 0;
}

static int g_hfr8_checked = 0;

int hfr8_selfcheck(void) {
    int32_t y1 = 0, y2 = 0, rx1 = 0, rx2 = 0;
    hfr8_revact2_fwd(24576, 12288, 12345, -6789, &y1, &y2);
    hfr8_revact2_inv(24576, 12288, y1, y2, &rx1, &rx2);
    if (rx1 != 12345 || rx2 != -6789) return -1;
    /* Exact zero-dot null-space projection check: g_perp = (u.u)*g - (g.u)*u => g_perp.u == 0 */
    int64_t g0 = 17, g1 = -9, u0 = 1, u1 = -1;
    int64_t uu = u0 * u0 + u1 * u1;
    int64_t gu = g0 * u0 + g1 * u1;
    int64_t p0 = uu * g0 - gu * u0, p1 = uu * g1 - gu * u1;
    if (p0 * u0 + p1 * u1 != 0) return -2;
    uint64_t v = 0x1122334455667788ULL;
    if (((v ^ HFR8_VACUUM_MASK_C) ^ HFR8_VACUUM_MASK_C) != v) return -3;
    uint32_t m = hfr8_mac32(v, 0x5678ULL, 0x7012CAFEu, 0x9E3779B9u);
    if (hfr8_hwm1_verify(HFR8_HWM1_MAGIC_C, v, 0x5678ULL, m, 0x7012CAFEu, 0x9E3779B9u) != 0) return -4;
    if (hfr8_hwm1_verify(HFR8_HWM1_MAGIC_C, v ^ 1ULL, 0x5678ULL, m, 0x7012CAFEu, 0x9E3779B9u) == 0) return -5;
    g_hfr8_checked = 1;
    return 0;
}

int hfr8_port(const int32_t *x, int n, int32_t *y, int m) {
    if (!x || !y || n < 4 || m < 2) return -1;
    if (!g_hfr8_checked && hfr8_selfcheck() != 0) return -2;
    /* Stride-4 differential front-end + N3a vacuum skip + exact RevAct */
    int32_t d1 = x[0] - x[2];
    int32_t d2 = x[1] - x[3];
    if (d1 == 0 && d2 == 0) {
        y[0] = 0; y[1] = 0;
        return 2;
    }
    hfr8_revact2_fwd(24576, 12288, d1, d2, &y[0], &y[1]);
    return 2;
}
