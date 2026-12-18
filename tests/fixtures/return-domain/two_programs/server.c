/* This program's `read_part` can fail with -2, which its caller expects. */
#include "shared.h"

static int total;

int read_part(int n)
{
	if (n > 9)
		return -1;
	if (total > 99)
		return -2;
	total += n;
	return 0;
}

int read_strict(int n)
{
	if (n > 9)
		return -1;
	total += n;
	return 0;
}

int main(int argc, char **argv)
{
	(void)argv;
	return load(argc) < 0 || load_strict(argc) < 0;
}
