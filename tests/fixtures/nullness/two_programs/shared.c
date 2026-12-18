/* Linked into both programs. */
#include "shared.h"

/* No program has both a `find` that fails and a `put` that needs a pointer. */
void store(int key)
{
	put(find(key));
}

/* The client has. */
void store_name(int key)
{
	put_name(find_name(key));
}
