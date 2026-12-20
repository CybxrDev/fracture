#include "all.h"
int far(struct d *d) {
    static int names[8];
    return names[d->x]; // EXPECT: trust-boundary
}
