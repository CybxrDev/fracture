/* NULL together with length 0 is a common way to pass nothing. */
#include <stddef.h>
#include <string.h>

struct msg { size_t used; unsigned char data[256]; };

static int put(struct msg *m, const void *v, size_t len)
{
	if (len > sizeof(m->data) - m->used)
		return -1;
	if (len != 0)
		memcpy(m->data + m->used, v, len);
	m->used += len;
	return 0;
}

static int sum(const unsigned char *v, size_t n)
{
	int total = 0;
	size_t i;

	for (i = 0; i < n; i++)
		total += v[i];
	return total;
}

int nothing(struct msg *m)
{
	return put(m, NULL, 0) + sum(NULL, 0);
}

/* A separate function, so that its line is only used by a real mismatch. */
static int put_all(struct msg *m, const void *v, size_t len)
{
	if (len != 0)
		memcpy(m->data, v, len); // EXPECT: nullness
	m->used = len;
	return 0;
}

int something(struct msg *m)
{
	return put_all(m, NULL, 4);
}

int cleared(struct msg *m)
{
	return put_all(m, NULL, 0);
}
