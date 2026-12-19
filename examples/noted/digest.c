#include "noted.h"

/* 1 if the digest matches, 0 if it does not, -1 if the note cannot be checked. */
int digest_check(const struct note *n)
{
    unsigned char sum = 0;
    size_t i;

    if (n->length > NOTE_MAX)
        return -1;
    for (i = 0; i < n->length; i++)
        sum ^= (unsigned char)n->text[i];
    return sum == n->digest[0] ? 1 : 0;
}
