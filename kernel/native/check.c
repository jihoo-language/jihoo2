// Check the emitted objects against a bit-by-bit oracle, then time
// calls across the same C ABI. Generation and checking are untimed.
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef void loop(uint64_t *, const uint64_t *, const uint64_t *, const uint64_t *, int64_t);
extern loop jihoo_select, jihoo_majority, jihoo_parity;
extern loop c_select, c_majority, c_parity;
extern void jihoo_tables(uint64_t *, uint64_t, uint64_t, uint64_t);

static const struct {
    const char *name;
    unsigned table;
    loop *generated;
    loop *reference;
} cases[] = {
    {"select",   0xca, jihoo_select,   c_select},
    {"majority", 0xe8, jihoo_majority, c_majority},
    {"parity",   0x96, jihoo_parity,   c_parity},
};

enum { words = 4096, repeats = 512, samples = 11 };
static uint64_t a[words], b[words], c[words], dst[words+2], ref[words+2];
static const uint64_t sentinel = UINT64_C(0xd03c971f5eb6a482);

static uint64_t random_word(void) {
    static uint64_t state = UINT64_C(0x43bae67318a25e99);
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}

static uint64_t oracle(unsigned table, uint64_t x, uint64_t y, uint64_t z) {
    uint64_t out = 0;
    for (int i = 0; i < 64; ++i) {
        unsigned input = 4 * ((x >> i) & 1) + 2 * ((y >> i) & 1) + ((z >> i) & 1);
        out |= (uint64_t)((table >> input) & 1) << i;
    }
    return out;
}

static void check_tables(void) {
    uint64_t tables[258];
    for (int i = 0; i < 128; ++i) {
        for (int j = 0; j < 258; ++j) tables[j] = sentinel;
        jihoo_tables(tables+1, a[i], b[i], c[i]);
        if (tables[0] != sentinel || tables[257] != sentinel) {
            fprintf(stderr, "bad table guard word at input %d\n", i);
            exit(1);
        }
        for (unsigned t = 0; t < 256; ++t) {
            uint64_t want = oracle(t, a[i], b[i], c[i]);
            if (tables[t+1] != want) {
                fprintf(stderr, "table %02x, input %d: got %016" PRIx64 ", expected %016" PRIx64 "\n",
                        t, i, tables[t+1], want);
                exit(1);
            }
        }
    }
}

static void check_loop(size_t k) {
    static const int lengths[] = {0, 1, 2, 3, 7, 8, 15, 16, 17, 63, 64, 65, words-1, words};
    for (size_t j = 0; j < sizeof lengths / sizeof *lengths; ++j) {
        int n = lengths[j];
        for (int i = 0; i < words+2; ++i) ref[i] = sentinel;
        for (int i = 0; i < n; ++i) ref[i+1] = oracle(cases[k].table, a[i], b[i], c[i]);
        for (int pass = 0; pass < 2; ++pass) {
            loop *f = pass ? cases[k].reference : cases[k].generated;
            for (int i = 0; i < words+2; ++i) dst[i] = sentinel;
            f(dst+1, a, b, c, n);
            if (memcmp(dst, ref, sizeof dst)) {
                fprintf(stderr, "%s %s failed for length %d\n", pass ? "C" : "Jihoo", cases[k].name, n);
                exit(1);
            }
        }
    }
}

// A store can feed the very next iteration. In-place operation and
// partial overlaps must have the same order as the scalar loop.
static void check_aliases(size_t k) {
    enum { count = 35 };
    for (int offset = -3; offset <= 3; ++offset) {
        uint64_t x[count+6], want[count+6];
        for (int i = 0; i < count+6; ++i) x[i] = want[i] = a[i];
        for (int i = 0; i < count; ++i)
            want[i+3+offset] = oracle(cases[k].table, want[i+3], b[i], c[i]);
        cases[k].generated(x+3+offset, x+3, b, c, count);
        if (memcmp(x, want, sizeof x)) {
            fprintf(stderr, "%s failed on overlapping arrays at offset %d\n", cases[k].name, offset);
            exit(1);
        }
    }
}

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) {
        perror("clock_gettime");
        exit(1);
    }
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static double measure(loop *f) {
    uint64_t start = now();
    for (int i = 0; i < repeats; ++i) f(dst, a, b, c, words);
    uint64_t elapsed = now() - start;
    if (memcmp(dst, ref, words * sizeof *dst)) {
        fprintf(stderr, "wrong result after timed run\n");
        exit(1);
    }
    return (double)elapsed / (words * repeats);
}

static int compare(const void *a0, const void *b0) {
    double x = *(const double *)a0, y = *(const double *)b0;
    return (x > y) - (x < y);
}

static double median(double *xs) {
    qsort(xs, samples, sizeof *xs, compare);
    return xs[samples/2];
}

static void benchmark(size_t k) {
    double jh[samples], cc[samples];
    for (int i = 0; i < words; ++i) ref[i] = oracle(cases[k].table, a[i], b[i], c[i]);
    for (int i = 0; i < samples; ++i) {
        if (i % 2) cc[i] = measure(cases[k].reference);
        jh[i] = measure(cases[k].generated);
        if (!(i % 2)) cc[i] = measure(cases[k].reference);
    }
    double t = median(jh), u = median(cc);
    printf("%-9s Jihoo %.3f ns/word   C %.3f ns/word   Jihoo/C %.2fx\n", cases[k].name, t, u, t/u);
}

int main(int argc, char **argv) {
    int check_only = argc == 2 && strcmp(argv[1], "--check-only") == 0;
    for (int i = 0; i < words; ++i) {
        a[i] = random_word();
        b[i] = random_word();
        c[i] = random_word();
    }
    // Exercise all eight assignments in every byte, then uniform inputs.
    a[0] = UINT64_C(0xf0f0f0f0f0f0f0f0);
    b[0] = UINT64_C(0xcccccccccccccccc);
    c[0] = UINT64_C(0xaaaaaaaaaaaaaaaa);
    a[1] = b[1] = c[1] = 0;
    a[2] = b[2] = c[2] = UINT64_MAX;
    check_tables();
    for (size_t k = 0; k < sizeof cases / sizeof *cases; ++k) {
        check_loop(k);
        check_aliases(k);
        if (!check_only) benchmark(k);
    }
    puts("Passed 256 tables on 128 u64 triples and 3 array loops on 14 lengths and 7 overlaps.");
    return 0;
}
