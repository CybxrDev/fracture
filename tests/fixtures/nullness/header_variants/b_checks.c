#include "slot.h"

int read_unchecked(int i) {
    return *slot_at(i); // EXPECT: nullness
}

int read_checked(int i) {
    int *p = slot_at(i);
    return p ? *p : -1;
}
