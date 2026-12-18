/* The other program. Its `find` never fails, so its `put` need not check. */
#include "shared.h"

static int slot;

int *find(int key)
{
	slot = key;
	return &slot;
}

void put(int *p)
{
	*p = 1;
}

int *find_name(int key)
{
	slot = key;
	return &slot;
}

void put_name(int *p)
{
	*p = 1;
}

int main(int argc, char **argv)
{
	(void)argv;
	store(argc);
	store_name(argc);
	return 0;
}
