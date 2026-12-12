typedef struct { float v[1]; } Lane;
typedef struct { Lane lane[1]; } Sample;
typedef struct { Sample (*apply)(Sample); } Callback;
typedef struct { signed char n; } Narrow;
typedef struct { _Bool value; } Flag;
typedef struct { int *p; } Pointer;
typedef struct {} Empty;
typedef struct { unsigned char a, b; } Pair;
// The empty array forces padding, so the aggregate stays in memory.
typedef struct { unsigned pad[0]; unsigned char value; } Padded;

extern Flag flip(Flag);
extern Narrow negate(Narrow);
extern Padded add_one(Padded);

Sample twice(Callback f, Sample x) {
    return f.apply(f.apply(x));
}

Pair inspect(Empty e, Flag f, Narrow x, Pointer p, Pair pair, Padded y) {
    if (!flip(f).value || *p.p != 42)
        return (Pair){0, 0};
    pair.a += negate(x).n;
    pair.b += add_one(y).value;
    return pair;
}
