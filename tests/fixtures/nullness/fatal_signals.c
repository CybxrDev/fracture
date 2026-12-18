/* A check that raises a fatal signal does not come back. */
#include <signal.h>
#include <stddef.h>

struct buf { unsigned char *d; size_t used, size; int max; };

static int check(const struct buf *b)
{
	if (b->used > b->size) {
		signal(SIGSEGV, SIG_DFL);
		raise(SIGSEGV);
		return -10;
	}
	return 0;
}

unsigned char *start(const struct buf *b)
{
	if (check(b) != 0)
		return NULL;
	return b->d;
}

int first(const struct buf *b)
{
	return *start(b);
}

/* SIGTERM and the like can be blocked or ignored: this may come back. */
static int check_softly(const struct buf *b)
{
	if (b->used > b->size) {
		raise(SIGTERM);
		return -10;
	}
	return 0;
}

unsigned char *start_softly(const struct buf *b)
{
	if (check_softly(b) != 0)
		return NULL;
	return b->d;
}

int first_softly(const struct buf *b)
{
	return *start_softly(b); // EXPECT: nullness
}
