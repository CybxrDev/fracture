/* A callee that needs a valid pointer moves the assumption to its callers. */
#include <stdlib.h>
#include <string.h>

struct buf { char *data; size_t len; };

static void append(struct buf *b, char c)
{
	b->data[b->len++] = c; // EXPECT: nullness
}

static void append_twice(struct buf *b, char c)
{
	append(b, c);
	append(b, c);
}

static void append_safe(struct buf *b, char c)
{
	if (b != NULL)
		append(b, c);
}

static struct buf *current(int on)
{
	static struct buf the_buf;

	return on ? &the_buf : NULL;
}

void mismatch(int on)
{
	struct buf *b = current(on);

	append_twice(b, 'x');
}

void guarded(int on)
{
	struct buf *b = current(on);

	append_safe(b, 'x');
	if (b)
		append_twice(b, 'y');
}

size_t library_requires_it(void)
{
	const char *home = getenv("HOME");

	return strlen(home); // EXPECT: nullness
}

size_t library_checked(void)
{
	const char *home = getenv("HOME");

	return home ? strlen(home) : 0;
}
