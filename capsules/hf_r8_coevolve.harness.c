/* hf_r8_coevolve.harness.c — Standalone Single-TU Crystal Harness for hf_r8_coevolve.kernel.c */
#include <stdint.h>
#include <stdio.h>

#define HFR8_HWM1_MAGIC_H 0x314D5748u /* "HWM1" LE */

extern int hfr8_hwm1_verify(uint32_t, uint64_t, uint64_t, uint32_t, uint32_t, uint32_t);
extern int hfr8_selfcheck(void);
extern int hfr8_port(const int32_t *, int, int32_t *, int);

int main(void) {
    if (hfr8_selfcheck() != 0) return 1;
    if (hfr8_hwm1_verify(HFR8_HWM1_MAGIC_H ^ 1u, 1ULL, 2ULL, 3u, 1u, 2u) == 0) return 2;
    if (hfr8_hwm1_verify(HFR8_HWM1_MAGIC_H, 1ULL, 2ULL, 0u, 1u, 2u) == 0) return 2;
    int32_t vac_in[4] = { 5000, -3000, 5000, -3000 }, out[2] = { 99, 99 };
    if (hfr8_port(vac_in, 4, out, 2) != 2 || out[0] != 0 || out[1] != 0) return 3;
    int32_t act_in[4] = { 9096, 1096, 5000, -3000 };
    if (hfr8_port(act_in, 4, out, 2) != 2) return 4;
    if (hfr8_port(NULL, 0, out, 2) != -1) return 5;
    printf("hf_r8_coevolve selfcheck=PASS port=(%d,%d) PASS\n", out[0], out[1]);
    return 0;
}
