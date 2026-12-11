#include <stddef.h>

extern void *memcpy(void *, const void *, size_t);
extern void *memmove(void *, const void *, size_t);
extern void *memset(void *, int, size_t);
extern int memcmp(const void *, const void *, size_t);

int test_memory_runtime(void) {
    unsigned char buf[16];
    unsigned char data[] = {0, 2, 128, 255};
    if (memset(buf, 0x1ff, sizeof(buf)) != buf || buf[15] != 255) return 1;
    if (memcpy(buf, data, sizeof(data)) != buf || memcmp(buf, data, sizeof(data))) return 2;
    if (memmove(buf + 1, buf, sizeof(data)) != buf + 1 || buf[0] != 0 ||
        memcmp(buf + 1, data, sizeof(data))) return 3;
    if (memmove(buf, buf + 1, sizeof(data)) != buf || memcmp(buf, data, sizeof(data))) return 4;
    if (memcmp(buf, data, 0) || memcmp(buf, data + 1, 1) >= 0 ||
        memcmp(data + 3, buf, 1) <= 0) return 5;
    return 0;
}
