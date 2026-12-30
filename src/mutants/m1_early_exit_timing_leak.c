/* Mutant M1: Early-exit byte equality leaks first mismatch index in trace! */
#include <stdint.h>
#include <stdio.h>
static size_t leaky_trace_steps(const uint8_t *a, const uint8_t *b, size_t n) {
    size_t steps = 0;
    for (size_t i = 0; i < n; ++i) {
        steps++;
        if (a[i] != b[i]) return steps;
    }
    return steps;
}
int main(void) {
    const uint8_t s[4] = {1, 2, 3, 4};
    const uint8_t g1[4] = {9, 2, 3, 4};
    const uint8_t g2[4] = {1, 2, 3, 9};
    if (leaky_trace_steps(s, g1, 4) != leaky_trace_steps(s, g2, 4)) {
        fprintf(stderr, "TIMING_LEAK_DETECTED\n");
        return 2;
    }
    return 0;
}
