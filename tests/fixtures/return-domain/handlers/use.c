/* -7 comes from one of two implementations behind a pointer and a wrapper. */
#include "ops.h"

int conn_verify(struct conn *c, const char *s)
{
	if (c->ops == 0)
		return 0;
	return c->ops->verify(s);
}

int login(struct conn *c, const char *s)
{
	int r = conn_verify(c, s);

	if (r == -1) // EXPECT: return-domain
		return -1;
	return 0;
}

int login_direct(struct conn *c, const char *s)
{
	if (c->ops->verify(s) == -1) // EXPECT: return-domain
		return -1;
	return 0;
}

int login_safe(struct conn *c, const char *s)
{
	if (conn_verify(c, s) != 0)
		return -1;
	if (c->ops->verify(s) < 0)
		return -1;
	return 0;
}
