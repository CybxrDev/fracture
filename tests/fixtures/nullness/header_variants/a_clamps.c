#define SLOT_CLAMPS
#include "slot.h"

/* Safe: here slot_at never returns NULL. */
int read_clamped(int i) { return *slot_at(i); }
