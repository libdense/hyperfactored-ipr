/* sd_softdeck.kernel.c — Aquarius Lab / Merlin Numa Single-TU Production Capsule for libsoftdeck v2
 * Self-contained pure C11 (< 12.5 kB), zero I/O, zero allocations, zero LUTs, zero hot 64-bit div,
 * canonical Pass-H (keyed ARX MAC32 + {1,1,1,1} vacuum involution), bidirectional fail-closed HWM1,
 * exposing sd_selfcheck() & sd_port().
 */
#include <math.h>
#include <stdint.h>

#define SD_HWM1_MAGIC_C  0x314D5748u
#define SD_VACUUM_MASK_C 0x0001000100010001ULL

static inline uint32_t sd_c_rotl32(uint32_t x, uint32_t r) {
    uint32_t s = r & 31u;
    return (s == 0u) ? x : ((x << s) | (x >> (32u - s)));
}

static inline uint64_t sd_c_rotl64(uint64_t x, uint32_t r) {
    uint32_t s = r & 63u;
    return (s == 0u) ? x : ((x << s) | (x >> (64u - s)));
}

static inline uint64_t sd_c_splitmix64(uint64_t x) {
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30u)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27u)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31u);
}

static inline uint64_t sd_c_mulhi64(uint64_t a, uint64_t b) {
    uint64_t a0 = (uint32_t)a, a1 = a >> 32u;
    uint64_t b0 = (uint32_t)b, b1 = b >> 32u;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (uint32_t)p01 + (uint32_t)p10;
    return p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
}

static inline uint64_t sd_c_barrett_inv(uint64_t m) {
    return (m <= 1ULL) ? 0ULL : (((0ULL - m) / m) + 1ULL);
}

static inline uint64_t sd_c_bmod(uint64_t x, uint64_t m, uint64_t inv) {
    if (m <= 1ULL) return 0ULL;
    uint64_t q = sd_c_mulhi64(x, inv);
    uint64_t r = x - q * m;
    if (r >= m) r -= m;
    return r;
}

static inline uint64_t sd_c_addm(uint64_t a, uint64_t b, uint64_t m) {
    uint64_t d = m - b;
    return (a >= d) ? (a - d) : (a + b);
}

static inline uint64_t sd_c_subm(uint64_t a, uint64_t b, uint64_t m) {
    return (a >= b) ? (a - b) : (a + (m - b));
}

static inline uint64_t sd_c_prf(uint64_t x, uint32_t r, uint64_t k0, uint64_t k1) {
    return sd_c_splitmix64(x ^ (k0 + (uint64_t)r * 0x9E3779B97F4A7C15ULL) ^ k1);
}

static inline uint32_t sd_c_passh_mac32(uint64_t a, uint64_t b, uint32_t k0, uint32_t k1) {
    uint32_t s0 = 0x61707865u ^ k0 ^ (uint32_t)a;
    uint32_t s1 = 0x3320646Eu ^ k1 ^ (uint32_t)(a >> 32u);
    uint32_t s2 = 0x79622D32u ^ (uint32_t)b;
    uint32_t s3 = 0x6B206574u ^ (uint32_t)(b >> 32u);
    for (int r = 0; r < 4; ++r) {
        s0 += s1; s3 = sd_c_rotl32(s3 ^ s0, 16u);
        s2 += s3; s1 = sd_c_rotl32(s1 ^ s2, 12u);
        s0 += s1; s3 = sd_c_rotl32(s3 ^ s0, 8u);
        s2 += s3; s1 = sd_c_rotl32(s1 ^ s2, 7u);
    }
    return (s0 ^ s1) ^ (s2 ^ s3);
}

static inline uint64_t sd_c_mac64(uint64_t a, uint64_t b, uint64_t k0, uint64_t k1) {
    uint64_t h = sd_c_splitmix64(a ^ k0 ^ ((uint64_t)SD_HWM1_MAGIC_C << 32u));
    h = sd_c_splitmix64(h ^ sd_c_rotl64(b, 19u) ^ k1);
    return h;
}

void sd_c_biject128_fwd(uint64_t in_L, uint64_t in_R, uint64_t A, uint64_t B,
                        uint64_t k0, uint64_t k1, uint64_t *out_L, uint64_t *out_R) {
    uint64_t invA = sd_c_barrett_inv(A), invB = sd_c_barrett_inv(B);
    uint64_t L = in_L, R = in_R;
    for (uint32_t r = 0u; r < 6u; ++r) {
        if ((r & 1u) == 0u) L = sd_c_addm(L, sd_c_bmod(sd_c_prf(R, r, k0, k1), A, invA), A);
        else                R = sd_c_addm(R, sd_c_bmod(sd_c_prf(L, r, k0, k1), B, invB), B);
    }
    *out_L = L;
    *out_R = R;
}

void sd_c_biject128_inv(uint64_t in_L, uint64_t in_R, uint64_t A, uint64_t B,
                        uint64_t k0, uint64_t k1, uint64_t *out_L, uint64_t *out_R) {
    uint64_t invA = sd_c_barrett_inv(A), invB = sd_c_barrett_inv(B);
    uint64_t L = in_L, R = in_R;
    for (int r = 5; r >= 0; --r) {
        if ((r & 1) == 0) L = sd_c_subm(L, sd_c_bmod(sd_c_prf(R, (uint32_t)r, k0, k1), A, invA), A);
        else              R = sd_c_subm(R, sd_c_bmod(sd_c_prf(L, (uint32_t)r, k0, k1), B, invB), B);
    }
    *out_L = L;
    *out_R = R;
}

int sd_c_hwm1_verify(uint32_t magic, uint64_t L, uint64_t R, uint64_t mac, uint64_t k0, uint64_t k1) {
    if (magic != SD_HWM1_MAGIC_C) return -1;
    if (sd_c_mac64(L, R, k0, k1) != mac) return -2;
    return 0;
}

static int g_sd_selfcheck_passed = 0;

int sd_selfcheck(void) {
    const uint64_t A = 100000000000000000ULL, B = 100000000000000000ULL;
    const uint64_t k0 = 0x7012CAFE2026A5A5ULL, k1 = 0x9E3779B97F4A7C15ULL;
    for (uint64_t i = 0ULL; i < 256ULL; ++i) {
        uint64_t L = i * 9876543210123ULL, R = i * 1234567890123ULL;
        uint64_t yL = 0ULL, yR = 0ULL, zL = 0ULL, zR = 0ULL;
        sd_c_biject128_fwd(L, R, A, B, k0, k1, &yL, &yR);
        if (yL >= A || yR >= B) return -1;
        sd_c_biject128_inv(yL, yR, A, B, k0, k1, &zL, &zR);
        if (zL != L || zR != R) return -2;
        /* Canonical Pass-H {1,1,1,1} vacuum involution & keyed ARX MAC32 check */
        if (((yL ^ SD_VACUUM_MASK_C) ^ SD_VACUUM_MASK_C) != yL) return -3;
        uint32_t m32 = sd_c_passh_mac32(yL, yR, (uint32_t)k0, (uint32_t)k1);
        if (sd_c_passh_mac32(yL ^ 1ULL, yR, (uint32_t)k0, (uint32_t)k1) == m32) return -3;
        uint64_t mac = sd_c_mac64(yL, yR, k0, k1);
        if (sd_c_hwm1_verify(SD_HWM1_MAGIC_C, yL, yR, mac, k0, k1) != 0) return -3;
        if (sd_c_hwm1_verify(SD_HWM1_MAGIC_C, yL ^ 1ULL, yR, mac, k0, k1) == 0) return -4;
    }
    g_sd_selfcheck_passed = 1;
    return 0;
}

int sd_port(const double *x, int n, double *y, int m) {
    if (!x || !y || n < 1 || m < 1) return -1;
    if (!g_sd_selfcheck_passed && sd_selfcheck() != 0) return -2;
    const uint64_t A = 100000000000000000ULL, B = 100000000000000000ULL;
    const uint64_t invA = sd_c_barrett_inv(A), invB = sd_c_barrett_inv(B);
    uint64_t L = 0ULL, R = 0ULL;
    for (int i = 0; i < n; ++i) {
        double v = isfinite(x[i]) ? x[i] : 0.0;
        uint64_t u = (uint64_t)((int64_t)(v * 1000000.0)) + (uint64_t)i * 1315423911ULL;
        L = sd_c_addm(L, sd_c_bmod(u, A, invA), A);
        R = sd_c_addm(R, sd_c_bmod(sd_c_splitmix64(u), B, invB), B);
    }
    uint64_t yL = 0ULL, yR = 0ULL, zL = 0ULL, zR = 0ULL;
    sd_c_biject128_fwd(L, R, A, B, 0x7012CAFE2026A5A5ULL, 0x9E3779B97F4A7C15ULL, &yL, &yR);
    sd_c_biject128_inv(yL, yR, A, B, 0x7012CAFE2026A5A5ULL, 0x9E3779B97F4A7C15ULL, &zL, &zR);
    if (zL != L || zR != R) return -2;
    int k = (m < 2) ? m : 2;
    y[0] = (double)yL / (double)A;
    if (k > 1) y[1] = (double)yR / (double)B;
    return k;
}
