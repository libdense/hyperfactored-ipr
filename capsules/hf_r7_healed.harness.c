/* hf_r7_healed.harness.c — Standalone Single-TU Crystal Harness for hf_r7_healed.kernel.c */
#include <stdint.h>
#include <stdio.h>

#define HFR7_HWM1_MAGIC_H 0x314D5748u /* "HWM1" LE */

extern int hfr7_hwm1_verify(uint32_t, uint64_t, uint64_t, uint32_t, uint32_t, uint32_t);
extern int hfr7_selfcheck(void);
extern int hfr7_port(const uint64_t *, int, uint64_t *, int);

int main(void) {
    if (hfr7_selfcheck() != 0) return 1;
    if (hfr7_hwm1_verify(HFR7_HWM1_MAGIC_H ^ 1u, 1ULL, 2ULL, 3u, 1u, 2u) == 0) return 2;
    if (hfr7_hwm1_verify(HFR7_HWM1_MAGIC_H, 1ULL, 2ULL, 0u, 1u, 2u) == 0) return 2;
    uint64_t in[4] = { 100ULL, 102ULL, 104ULL, 0x0000FFFFFFFFFFFFULL };
    uint64_t out[2] = { 0ULL, 0ULL };
    if (hfr7_port(in, 4, out, 2) != 2) return 3;
    if (out[0] != 103ULL || out[1] != 255ULL) return 4;
    if (hfr7_port(NULL, 0, out, 2) != -1) return 5;
    printf("hf_r7_healed selfcheck=PASS port=(%llu,%llu) PASS\n",
           (unsigned long long)out[0], (unsigned long long)out[1]);
    return 0;
}
