/* Stand-in: the one Nettle 2.7 header that GnuTLS 3.2 includes outside lib/nettle. */
#ifndef NETTLE_MEMXOR_H
#define NETTLE_MEMXOR_H
#include <stdlib.h>
#include <stdint.h>
uint8_t *memxor(uint8_t *dst, const uint8_t *src, size_t n);
uint8_t *memxor3(uint8_t *dst, const uint8_t *a, const uint8_t *b, size_t n);
#endif
