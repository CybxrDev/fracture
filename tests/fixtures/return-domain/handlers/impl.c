#include <stdlib.h>
#include <string.h>
#include "ops.h"

static int plain_verify(const char *s)
{
	return s[0] ? 0 : -1;
}

static int strict_verify(const char *s)
{
	int r = -1;
	char *copy = strdup(s);

	if (copy == NULL) {
		r = -7;
		goto out;
	}
	if (copy[0] == 'x')
		r = 0;
	free(copy);
out:
	return r;
}

const struct ops plain_ops = { plain_verify };
const struct ops strict_ops = { .verify = strict_verify };
