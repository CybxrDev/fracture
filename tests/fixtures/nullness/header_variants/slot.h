/* One function, two bodies: which one a file gets depends on its macros. */
static int slots[4];
#ifdef SLOT_CLAMPS
static int *slot_at(int i) { return &slots[i & 3]; }
#else
static int *slot_at(int i) { return i < 0 || i > 3 ? 0 : &slots[i]; }
#endif
