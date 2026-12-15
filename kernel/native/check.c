// Check the emitted objects against a bit-by-bit oracle, then time
// calls across the same C ABI. Generation and checking are untimed.
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef void loop(uint64_t *, const uint64_t *, const uint64_t *, const uint64_t *, int64_t);
extern loop jihoo_select, jihoo_majority, jihoo_parity, jihoo_controlled;
extern loop c_select, c_majority, c_parity, c_controlled;
typedef void transform(uint64_t *, uint64_t *, uint64_t *, int64_t);
extern transform jihoo_forward, jihoo_backward, c_forward, c_backward;
extern void jihoo_table(int64_t, uint64_t *, const uint64_t *, const uint64_t *,
                        const uint64_t *, int64_t);

static const struct {
    const char *name;
    unsigned table;
    loop *generated;
    loop *reference;
} cases[] = {
    {"select",     0xca, jihoo_select,     c_select},
    {"majority",   0xe8, jihoo_majority,   c_majority},
    {"parity",     0x96, jihoo_parity,     c_parity},
    {"controlled", 0x6a, jihoo_controlled, c_controlled},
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

// Include both scalar and packed iterations, with guard words.
static void check_tables(void) {
    enum { count = 128, margin = 8 };
    uint64_t out[count+2*margin], want[count+2*margin];
    const int lengths[] = {0, 1, 2, 3, 4, count-1, count};
    for (unsigned t = 0; t < 256; ++t) {
        for (size_t j = 0; j < sizeof lengths / sizeof *lengths; ++j) {
            int n = lengths[j];
            for (int i = 0; i < count+2*margin; ++i) out[i] = want[i] = sentinel;
            for (int i = 0; i < n; ++i) want[i+1] = oracle(t, a[i], b[i], c[i]);
            jihoo_table(t, out+1, a, b, c, n);
            if (memcmp(out, want, sizeof out)) {
                fprintf(stderr, "table %02x failed for length %d\n", t, n);
                exit(1);
            }
        }
        // A store can feed the next iteration. Check both directions.
        for (int offset = -margin; offset <= margin; ++offset) {
            memcpy(out, a, sizeof out);
            memcpy(want, a, sizeof want);
            for (int i = 0; i < count; ++i)
                want[i+margin+offset] = oracle(t, want[i+margin], b[i], c[i]);
            jihoo_table(t, out+margin+offset, out+margin, b, c, count);
            if (memcmp(out, want, sizeof out)) {
                fprintf(stderr, "table %02x failed at offset %d\n", t, offset);
                exit(1);
            }
        }
    }
}

static const int lengths[] = {
    0, 1, 2, 3, 7, 8, 15, 16, 17, 63, 64, 65,
    255, 256, 257, 259, 260, 271, 272, 273,
    1023, 1024, 1025, 1026, 1027, 1028, words-1, words
};

static void check_loop(size_t k) {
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

// Keep guards around every array and check all three results before
// applying the inverse. Round trips alone would allow two identities.
enum { stride = words+6 };
typedef uint64_t block[3][stride];
static _Alignas(32) block work, expected, original;

static void init_block(int n) {
    for (int k = 0; k < 3; ++k)
        for (int i = 0; i < stride; ++i)
            original[k][i] = sentinel;
    memcpy(original[0]+1, a, n*sizeof *a);
    memcpy(original[1]+1, b, n*sizeof *b);
    memcpy(original[2]+1, c, n*sizeof *c);
    memcpy(work, original, sizeof work);
}

static void apply(transform *f, int n) {
    f(work[0]+1, work[1]+1, work[2]+1, n);
}

static void check_routes(void) {
    const unsigned tables[2][3] = {{0xcc, 0xaa, 0x78}, {0x6a, 0xf0, 0xcc}};
    transform *pairs[2][2] = {{jihoo_forward, jihoo_backward}, {c_forward, c_backward}};
    for (size_t j = 0; j < sizeof lengths / sizeof *lengths; ++j) {
        int n = lengths[j];
        init_block(n);
        for (int dir = 0; dir < 2; ++dir) {
            memcpy(expected, original, sizeof expected);
            for (int k = 0; k < 3; ++k)
                for (int i = 0; i < n; ++i)
                    expected[k][i+1] = oracle(tables[dir][k], a[i], b[i], c[i]);
            for (int pass = 0; pass < 2; ++pass) {
                apply(pairs[pass][dir], n);
                if (memcmp(work, expected, sizeof work)) {
                    fprintf(stderr, "%s %s failed for length %d\n", pass ? "C" : "Jihoo",
                            dir ? "inverse" : "forward", n);
                    exit(1);
                }
                apply(pairs[pass][!dir], n);
                if (memcmp(work, original, sizeof work)) {
                    fprintf(stderr, "round trip failed for length %d\n", n);
                    exit(1);
                }
            }
        }
    }
}

// With overlap the scalar store order determines the next input.
// Compare with the handwritten loops, including cases where only two
// of the streams overlap. The third can be any of the three arrays.
enum { max_overlap = 1029, padding = 8, span = max_overlap+2*padding };
_Static_assert(3*span <= words, "test data must cover all three streams");

static void check_layout(int n, int x, int y, int z) {
    _Alignas(32) uint64_t got[3*span], want[3*span];
    transform *generated[2] = {jihoo_forward, jihoo_backward};
    transform *reference[2] = {c_forward, c_backward};
    for (int dir = 0; dir < 2; ++dir) {
        memcpy(got, a, sizeof got);
        memcpy(want, a, sizeof want);
        generated[dir](got+x, got+y, got+z, n);
        reference[dir](want+x, want+y, want+z, n);
        if (memcmp(got, want, sizeof got)) {
            fprintf(stderr, "direction %d failed at length %d and offsets %d, %d, %d\n",
                    dir, n, x, y, z);
            exit(1);
        }
    }
}

static void check_route_overlaps(int n) {
    int separate = n+2*padding;
    for (int j = 0; j <= 2*padding; ++j) {
        for (int k = 0; k <= 2*padding; ++k)
            check_layout(n, padding, j, k);
        check_layout(n, separate, padding, j);
        check_layout(n, j, separate, padding);
        check_layout(n, padding, j, separate);
    }
}

// Include every combination of word offsets within a 32-byte vector.
static void check_alignments(void) {
    for (int x = 0; x < 4; ++x)
        for (int y = 0; y < 4; ++y)
            for (int z = 0; z < 4; ++z)
                check_layout(max_overlap, x, span+y, 2*span+z);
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
    printf("%-10s Jihoo %.3f ns/word   C %.3f ns/word   Jihoo/C %.2fx\n", cases[k].name, t, u, t/u);
}

static double measure_routes(transform *forward, transform *backward, int vary_offsets) {
    _Static_assert(repeats % 128 == 0, "each layout must get the same number of round trips");
    init_block(words);
    uint64_t start = now();
    for (int i = 0; i < repeats/2; ++i) {
        int layout = vary_offsets ? i : 0;
        uint64_t *x = work[0]+1+(layout & 3);
        uint64_t *y = work[1]+1+((layout >> 2) & 3);
        uint64_t *z = work[2]+1+((layout >> 4) & 3);
        forward(x, y, z, words);
        backward(x, y, z, words);
    }
    uint64_t elapsed = now() - start;
    if (memcmp(work, original, sizeof work)) {
        fprintf(stderr, "wrong result after timed round trip\n");
        exit(1);
    }
    return (double)elapsed / (words * repeats);
}

static void benchmark_routes(int vary_offsets) {
    double jh[samples], cc[samples];
    for (int i = 0; i < samples; ++i) {
        if (i % 2) cc[i] = measure_routes(c_forward, c_backward, vary_offsets);
        jh[i] = measure_routes(jihoo_forward, jihoo_backward, vary_offsets);
        if (!(i % 2)) cc[i] = measure_routes(c_forward, c_backward, vary_offsets);
    }
    double t = median(jh), u = median(cc);
    printf("%-10s Jihoo %.3f ns/triple C %.3f ns/triple Jihoo/C %.2fx\n",
           vary_offsets ? "layouts" : "routes", t, u, t/u);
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
        if (!check_only) benchmark(k);
    }
    check_routes();
    check_route_overlaps(65);
    check_route_overlaps(277);
    check_route_overlaps(max_overlap);
    check_alignments();
    if (!check_only) {
        benchmark_routes(0);
        benchmark_routes(1);
    }
    printf("Passed 256 truth tables on 128 u64 triples and 17 overlaps, "
           "plus %zu loops and reversible transforms on %zu lengths with overlap checks.\n",
           sizeof cases / sizeof *cases, sizeof lengths / sizeof *lengths);
    return 0;
}
