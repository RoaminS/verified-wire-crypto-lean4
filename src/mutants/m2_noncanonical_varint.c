/* Mutant M2: Non-canonical varint accepts overlong 0x80 0x00 as 0 (malleability CVE). */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
static bool buggy_decode(const uint8_t *buf, size_t len, uint64_t *out) {
    uint64_t acc = 0; unsigned shift = 0;
    for (size_t i = 0; i < len && i < 10; ++i) {
        acc |= ((uint64_t)(buf[i] & 0x7FU)) << shift;
        if ((buf[i] & 0x80U) == 0) { *out = acc; return true; }
        shift += 7;
    }
    return false;
}
int main(void) {
    const uint8_t overlong[2] = {0x80, 0x00};
    uint64_t v = 99;
    if (buggy_decode(overlong, 2, &v) && v == 0) {
        fprintf(stderr, "NONCANONICAL_MALLEABILITY_ACCEPTED\n");
        return 2;
    }
    return 0;
}
