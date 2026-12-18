/* One program. Its `find` can fail, and its `put` copes with that. */
#include <stddef.h>
#include "shared.h"

static int slot;

int *find(int key)
{
	return key > 9 ? NULL : &slot;
}

void put(int *p)
{
	if (p != NULL)
		*p = 1;
}

int *find_name(int key)
{
	return key > 9 ? NULL : &slot;
}

void put_name(int *p)
{
	*p = 1; // EXPECT: nullness
}

int main(int argc, char **argv)
{
	(void)argv;
	store(argc);
	store_name(argc);
	return 0;
}
