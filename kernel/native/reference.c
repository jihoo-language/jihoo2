// Handwritten C implementations, compiled separately from the driver.
#include <stdint.h>

void c_select(uint64_t *out, const uint64_t *x, const uint64_t *y, const uint64_t *z, int64_t n) {
    for (int64_t i = 0; i < n; ++i)
        out[i] = (x[i] & y[i]) | (~x[i] & z[i]);
}

void c_majority(uint64_t *out, const uint64_t *x, const uint64_t *y, const uint64_t *z, int64_t n) {
    for (int64_t i = 0; i < n; ++i)
        out[i] = (x[i] & y[i]) | ((x[i] ^ y[i]) & z[i]);
}

void c_parity(uint64_t *out, const uint64_t *x, const uint64_t *y, const uint64_t *z, int64_t n) {
    for (int64_t i = 0; i < n; ++i)
        out[i] = x[i] ^ y[i] ^ z[i];
}
