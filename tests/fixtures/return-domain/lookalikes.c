/* Pairs of tests that look alike; only the marked ones lose a failure. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int fetch(int fd, char *b, size_t n)
{
	ssize_t r;

	do {
		r = read(fd, b, n);
	} while (r == -1 && errno == EINTR);
	if (r == -1)
		return -errno;
	return (int)r;
}

int errno_as_minus_one(int fd, char *b)
{
	int r = fetch(fd, b, 4);

	if (r == -1) // EXPECT: return-domain
		return -1;
	return 0;
}

int one_code_first(int fd, char *b)
{
	int r = fetch(fd, b, 4);

	if (r == -EAGAIN)
		return 0;
	if (r < 0)
		return -1;
	return r;
}

int compared_with_a_variable(int in, int out)
{
	char buf[99];
	ssize_t n;

	while ((n = read(in, buf, 99)) > 0)
		if (write(out, buf, n) != n)
			return -1;
	return n < 0 ? -1 : 0;
}

int timeout_and_error(struct pollfd *p)
{
	int r = poll(p, 1, 10);

	if (r == 0)
		return 0;
	if (r < 0)
		return -1;
	return 1;
}

static int next_token(const char **s)
{
	if (!**s)
		return -1;
	if (**s == '#')
		return -2;
	return *(*s)++;
}

int until_end(const char *s)
{
	int c, n = 0;

	while ((c = next_token(&s)) != -1) // EXPECT: return-domain
		n += c;
	return n;
}

int until_end_or_error(const char *s)
{
	int c, n = 0;

	while ((c = next_token(&s)) >= 0)
		n += c;
	return n;
}

static int find(const int *a, int n, int k)
{
	for (int i = 0; i < n; i++)
		if (a[i] == k)
			return i;
	return -1;
}

int has(const int *a, int n, int k)
{
	return find(a, n, k) != 0; // EXPECT: return-domain
}

int has_safe(const int *a, int n, int k)
{
	return find(a, n, k) != -1;
}

/* 0 is normal, 1 is special, negatives are failures. */
static int config(FILE *f)
{
	char line[10];

	if (!f)
		return -1;
	if (!fgets(line, 10, f))
		return -2;
	if (line[0] == '#')
		return 1;
	return 0;
}

int logs_one_code(FILE *f)
{
	int r = config(f);

	if (r == -2)
		puts("end of file");
	if (r)
		return -1;
	return 0;
}

int retries(FILE *f)
{
	int r;

	while ((r = config(f)) == 1)
		;
	return r;
}

void any_nonzero_stops(FILE *f)
{
	int r = config(f);

	if (r)
		return;
	puts("a");
	puts("b");
}

int as_unsigned(FILE *f)
{
	unsigned r = config(f);

	if (r == (unsigned)-1) // EXPECT: return-domain
		return -1;
	return 0;
}

int as_unsigned_safe(FILE *f)
{
	unsigned r = config(f);

	if (r > 1)
		return -1;
	return 0;
}

int tested_later(FILE *f)
{
	int r = config(f);
	int bad = r == -1; // EXPECT: return-domain

	puts("x");
	if (bad)
		return -1;
	return 0;
}

enum status { OK = 0, NO_MEMORY = 5, NO_FILE = 6 };

static enum status setup(const char *p, char **out)
{
	*out = strdup(p);
	if (!*out)
		return NO_MEMORY;
	if (open(p, O_RDONLY) < 0)
		return NO_FILE;
	return OK;
}

int one_case(const char *p, char **out)
{
	switch (setup(p, out)) { // EXPECT: return-domain
	case NO_MEMORY:
		return -1;
	default:
		break;
	}
	return 0;
}

int default_fails(const char *p, char **out)
{
	switch (setup(p, out)) {
	case NO_MEMORY:
		return -1;
	case OK:
		return 0;
	default:
		puts("?");
		return -1;
	}
}

int formatted(char *b, size_t n)
{
	if (snprintf(b, n, "x") == -1)
		return -1;
	return 0;
}
