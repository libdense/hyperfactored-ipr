/* sd_softdeck.harness.c — Standalone Single-TU Crystal Harness for sd_softdeck.kernel.c */
#include <stdint.h>
#include <stdio.h>

#define SD_HWM1_MAGIC_H 0x314D5748u /* "HWM1" LE */

extern void sd_c_biject128_fwd(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
extern void sd_c_biject128_inv(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
extern int sd_c_hwm1_verify(uint32_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern int sd_selfcheck(void);
extern int sd_port(const double *, int, double *, int);

int main(void) {
    if (sd_selfcheck() != 0) return 1;
    const uint64_t A = 100000000000000000ULL, B = 100000000000000000ULL;
    const uint64_t k0 = 0x7012CAFE2026A5A5ULL, k1 = 0x9E3779B97F4A7C15ULL;
    for (uint64_t i = 0ULL; i < 65536ULL; ++i) {
        uint64_t yL = 0ULL, yR = 0ULL, zL = 0ULL, zR = 0ULL;
        sd_c_biject128_fwd(i * 1000003ULL, i * 2000003ULL, A, B, k0, k1, &yL, &yR);
        sd_c_biject128_inv(yL, yR, A, B, k0, k1, &zL, &zR);
        if (zL != i * 1000003ULL || zR != i * 2000003ULL) return 2;
    }
    /* Deliberate corrupted HWM1 inbound counterexamples must fail closed */
    if (sd_c_hwm1_verify(SD_HWM1_MAGIC_H ^ 1u, 1ULL, 2ULL, 3ULL, k0, k1) == 0) return 3;
    if (sd_c_hwm1_verify(SD_HWM1_MAGIC_H, 1ULL, 2ULL, 0ULL, k0, k1) == 0) return 3;
    double in[2] = { 3.14159, -2.71828 }, out[2] = { 0.0, 0.0 };
    if (sd_port(in, 2, out, 2) != 2) return 4;
    if (sd_port(NULL, 0, out, 2) != -1) return 5;
    printf("sd_softdeck inv=65536/65536 port=(%.6f,%.6f) PASS\n", out[0], out[1]);
    return 0;
}
