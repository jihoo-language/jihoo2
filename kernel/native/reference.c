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

void c_controlled(uint64_t *out, const uint64_t *x, const uint64_t *y, const uint64_t *z, int64_t n) {
    for (int64_t i = 0; i < n; ++i)
        out[i] = z[i] ^ (x[i] & y[i]);
}

void c_forward(uint64_t *a, uint64_t *b, uint64_t *c, int64_t n) {
    for (int64_t i = 0; i < n; ++i) {
        uint64_t x = a[i], y = b[i], z = c[i];
        a[i] = y;
        b[i] = z;
        c[i] = x ^ (y & z);
    }
}

void c_backward(uint64_t *a, uint64_t *b, uint64_t *c, int64_t n) {
    for (int64_t i = 0; i < n; ++i) {
        uint64_t x = a[i], y = b[i], z = c[i];
        a[i] = z ^ (x & y);
        b[i] = x;
        c[i] = y;
    }
}
