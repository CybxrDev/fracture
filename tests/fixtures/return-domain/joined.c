/* Results kept in shared variables, and merged before the test. */
#include <stdio.h>
#include <stdlib.h>

struct ctx { int err; char *p; };

static int fill(struct ctx *c, int n)
{
	int ret = -1;

	c->p = malloc(n);
	if (c->p == NULL)
		return -12;
	if (n > 3)
		goto out;
	ret = 0;
out:
	return ret;
}

int same_variable(struct ctx *c)
{
	int ret = fill(c, 1);

	if (ret == -1) // EXPECT: return-domain
		goto out;
	ret = 0;
out:
	return ret;
}

int same_variable_kept(struct ctx *c)
{
	int ret = fill(c, 1);

	if (ret == -1)
		puts("failed");
	if (ret)
		goto out;
	puts("filled");
out:
	return ret;
}

int in_a_field(struct ctx *c)
{
	c->err = fill(c, 1);
	if (c->err == -1) // EXPECT: return-domain
		return -1;
	return 0;
}

int maybe_called(struct ctx *c, int wanted)
{
	int r = 0;

	if (wanted)
		r = fill(c, 1);
	if (r == -1) // EXPECT: return-domain
		return -1;
	return 0;
}

void exits(struct ctx *c)
{
	if (fill(c, 1) == -1) { // EXPECT: return-domain
		perror("fill");
		exit(1);
	}
	puts(c->p);
}

int rules_out_the_rest(struct ctx *c)
{
	int r = fill(c, 1);

	if (!(r == 0 || r == -1))
		abort();
	if (r == -1)
		return -1;
	return 0;
}
