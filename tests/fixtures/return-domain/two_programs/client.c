/* Here `read_part` only fails with -1, but `read_strict` also with -2. */
#include "shared.h"

static int total;

int read_part(int n)
{
	if (n > 9)
		return -1;
	total += n;
	return 0;
}

int read_strict(int n)
{
	if (n > 9)
		return -1;
	if (total > 99)
		return -2;
	total += n;
	return 0;
}

int start(int n)
{
	if (load(n) == -1)
		return -1;
	return 0;
}

int start_strict(int n)
{
	if (load_strict(n) == -1) // EXPECT: return-domain
		return -1;
	return 0;
}

int main(int argc, char **argv)
{
	(void)argv;
	return start(argc) < 0 || start_strict(argc) < 0;
}
