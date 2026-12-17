/* A result nobody looks at, though all other callers do. */
#include <stdio.h>
#include <unistd.h>

static int drop(int id)
{
	if (setuid(id) == -1)
		return -1;
	return 0;
}

int a(void) { return drop(1) < 0 ? 1 : 0; }
int b(void) { if (drop(2) != 0) return 1; return 0; }
int c(void) { return drop(3); }

void d(void)
{
	drop(4); // EXPECT: return-domain
	puts("dropped");
}

/* Already failing: nothing more to do about it. */
int e(int fd, char *buf)
{
	if (read(fd, buf, 1) == -1) {
		drop(5);
		return -1;
	}
	return 0;
}

/* Rarely checked: no rule to break. */
static int note(const char *s)
{
	if (write(2, s, 1) == -1)
		return -1;
	return 0;
}

void f(void)
{
	note("a");
	note("b");
	if (note("c") < 0)
		puts("lost");
}
