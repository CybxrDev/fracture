/* A negative failure taken for "true". */
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

struct key { unsigned char mac[32]; };

/* 1: matches, 0: does not, -1: could not be decided. */
static int mac_check(const struct key *k, const unsigned char *data, size_t n)
{
	unsigned char *copy = malloc(n);
	int same;

	if (copy == NULL)
		return -1;
	memcpy(copy, data, n);
	same = n == 32 && memcmp(copy, k->mac, 32) == 0;
	free(copy);
	if (!same)
		return 0;
	return 1;
}

int accept_not(const struct key *k, const unsigned char *d, size_t n)
{
	if (!mac_check(k, d, n)) // EXPECT: return-domain
		return -1;
	return 0;
}

int accept_if(const struct key *k, const unsigned char *d, size_t n)
{
	if (mac_check(k, d, n)) // EXPECT: return-domain
		return 0;
	return -1;
}

bool accept_bool(const struct key *k, const unsigned char *d, size_t n)
{
	return mac_check(k, d, n); // EXPECT: return-domain
}

int accept_one(const struct key *k, const unsigned char *d, size_t n)
{
	if (mac_check(k, d, n) != 1)
		return -1;
	return 0;
}

int accept_positive(const struct key *k, const unsigned char *d, size_t n)
{
	int r = mac_check(k, d, n);

	return r > 0 ? 0 : -1;
}

int accept_less_equal(const struct key *k, const unsigned char *d, size_t n)
{
	if (mac_check(k, d, n) <= 0)
		return -1;
	return 0;
}

int accept_twice(const struct key *k, const unsigned char *d, size_t n)
{
	int r = mac_check(k, d, n);

	if (r < 0)
		return -2;
	if (!r)
		return -1;
	return 0;
}

/* A library count: -1 becomes a huge size. */
void copy_some(int fd, char *out)
{
	char buf[64];
	ssize_t n = read(fd, buf, sizeof(buf));

	if (n == 0) // EXPECT: return-domain
		return;
	memcpy(out, buf, n);
}

void copy_some_safe(int fd, char *out)
{
	char buf[64];
	ssize_t n = read(fd, buf, sizeof(buf));

	if (n <= 0)
		return;
	memcpy(out, buf, n);
}

/* 0: fine, 1: nothing to do, -1: failed. Any non-zero stops the caller. */
static int prepare(int fd, char *buf)
{
	if (buf[0] == 'q')
		return 1;
	if (read(fd, buf, 1) == -1)
		return -1;
	return 0;
}

int stop_on_any(int fd, char *buf)
{
	if (prepare(fd, buf))
		return -1;
	return 0;
}

int stop_on_any_as_one(int fd, char *buf)
{
	if (prepare(fd, buf) != 0)
		return 1;
	return 0;
}

/* Orderings are not failures. */
static int compare(const struct key *a, const struct key *b)
{
	if (a->mac[0] < b->mac[0])
		return -1;
	if (a->mac[0] > b->mac[0])
		return 1;
	return 0;
}

static int compare_wrapped(const struct key *a, const struct key *b)
{
	int r = compare(a, b);

	return r;
}

int same_key(const struct key *a, const struct key *b)
{
	if (!compare(a, b))
		return 0;
	if (compare_wrapped(a, b))
		return -1;
	return strcmp((const char *)a->mac, (const char *)b->mac) ? -1 : 0;
}
