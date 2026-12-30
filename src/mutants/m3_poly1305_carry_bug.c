/* Mutant M3: Poly1305 limb carry drops *5 reduction factor on wrap-around. */
#include <stdint.h>
#include <stdio.h>
int main(void) {
    uint64_t h[5] = {0, 0, 0, 0, 1ULL << 26}; /* equals 2^130 == 5 (mod 2^130 - 5) */
    uint64_t c = h[4] >> 26;
    h[4] &= (1ULL << 26) - 1ULL;
    h[0] += c; /* BUG: missing * 5ULL */
    if (h[0] != 5ULL) {
        fprintf(stderr, "POLY1305_MOD_REDUCTION_CORRUPT\n");
        return 2;
    }
    return 0;
}
