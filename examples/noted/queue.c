#include "noted.h"

#include <stdlib.h>

#define SLOTS 16

static struct note *slots[SLOTS];
static int used;

/* Takes over the note. If the queue is full, frees it and returns -1. */
int queue_push(struct note *n)
{
    if (used == SLOTS) {
        free(n);
        return -1;
    }
    slots[used++] = n;
    return 0;
}
