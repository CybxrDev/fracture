/* Linked into both programs. */
#include "shared.h"

int load(int n)
{
	return read_part(n);
}

int load_strict(int n)
{
	return read_strict(n);
}
