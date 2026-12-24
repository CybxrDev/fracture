// Masks, shifts and remainders, as ciphers and hashes use them.
#include <stdint.h>
#include <string.h>

static const uint32_t box[256] = {1};

static uint32_t get32(const unsigned char *p) {
    return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
}

uint32_t masked(const unsigned char *p) {
    int32_t x = (int32_t)get32(p) - 5;
    return box[(x >> 24) & 0xff] ^ box[x & 0xff];
}

uint32_t only_below(const unsigned char *p) {
    int32_t x = (int32_t)get32(p) - 5;
    if (x > 0xff)
        return 0;
    return box[x]; // EXPECT: trust-boundary
}

// The upper bits are tested, not masked away.
int bits(const unsigned char *p) {
    uint32_t x = get32(p);
    if (x & 0xffff0000) {
        if (x & 0xff000000)
            return box[x >> 24];
        return box[x >> 16];
    }
    if (x & 0xff00)
        return box[x >> 8];
    return box[x];
}

int some_bits(const unsigned char *p) {
    uint32_t x = get32(p);
    if (x & 0xff00)
        return 0;
    return box[x]; // EXPECT: trust-boundary
}

// A table read at a distance, through a cast that FIR does not show.
uint32_t shifted_table(const unsigned char *p) {
    return ((const uint32_t *)((const unsigned char *)box + 1))[get32(p) >> 24];
}

uint32_t one_too_far(const unsigned char *p) {
    return box[(get32(p) >> 24) + 1]; // EXPECT: trust-boundary
}

// Two words mixed are not an index any more; one with a constant still is.
uint32_t mixed(const unsigned char *p, const uint32_t *key, const uint32_t *big) {
    return big[get32(p) ^ key[0]];
}

uint32_t disguised(const unsigned char *p, const uint32_t *big) {
    return big[get32(p) ^ 0x55aa55aa]; // EXPECT: trust-boundary
}

// What is missing to a whole block is not negative.
void pad(const unsigned char *p, unsigned char *out, int block) {
    int n = (int)get32(p);
    memset(out, 0, block - n % block);
}

void rest(const unsigned char *p, unsigned char *out, int block) {
    int n = (int)get32(p);
    memset(out, 0, n - block); // EXPECT: trust-boundary
}

// A remainder is below what it was divided by, which the program chose.
uint32_t slot(const unsigned char *p, const uint32_t *table, uint32_t slots) {
    return table[get32(p) % slots];
}

uint32_t signed_slot(const unsigned char *p, const uint32_t *table, int slots) {
    int32_t x = (int32_t)get32(p);
    return table[x % slots]; // EXPECT: trust-boundary
}

// The top `bits` bits of a hash. Shifted by less, it can be anything.
uint32_t top_bits(const unsigned char *p, const uint32_t *table, int bits) {
    return table[(get32(p) * 2654435761U) >> (32 - bits)];
}

uint32_t low_shift(const unsigned char *p, const uint32_t *table, int bits) {
    return table[get32(p) >> bits]; // EXPECT: trust-boundary
}
