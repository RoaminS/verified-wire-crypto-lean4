/* Mutant M4: ChaCha20 quarter-round rotation typo (15 instead of 16). */
#include <stdint.h>
#include <stdio.h>
static inline uint32_t rotl32(uint32_t x, unsigned n) { return (x << n) | (x >> (32U - n)); }
int main(void) {
    uint32_t a = 0x11111111U, b = 0x01020304U, c = 0x9b8d6f43U, d = 0x01234567U;
    a += b; d ^= a; d = rotl32(d, 15); /* BUG: 15 instead of 16 */
    c += d; b ^= c; b = rotl32(b, 12);
    a += b; d ^= a; d = rotl32(d, 8);
    c += d; b ^= c; b = rotl32(b, 7);
    if (a != 0xea2a92f4U) {
        fprintf(stderr, "CHACHA20_VECTOR_MISMATCH\n");
        return 2;
    }
    return 0;
}
