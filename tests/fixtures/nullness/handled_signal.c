/* A handler for the signal is installed through a wrapper, so the check that
 * raises it can come back. */
#include <signal.h>
#include <stddef.h>

struct buf { unsigned char *d; size_t used, size; };
static volatile sig_atomic_t faults;

static void on_fault(int sig)
{
	(void)sig;
	faults++;
}

static void install(int sig, void (*handler)(int))
{
	struct sigaction sa;

	sigemptyset(&sa.sa_mask);
	sa.sa_flags = 0;
	sa.sa_handler = handler;
	sigaction(sig, &sa, NULL);
}

static int check(const struct buf *b)
{
	if (b->used > b->size) {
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
	install(SIGFPE, SIG_DFL);
	install(SIGSEGV, on_fault);
	return *start(b); // EXPECT: nullness
}
