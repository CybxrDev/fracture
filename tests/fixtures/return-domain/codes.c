/* A family of negative codes, tested against only one of them. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define E_RANGE (-2)
#define E_NOMEM (-3)

struct rec { char *text; size_t len; };

static int rec_load(struct rec *r, const char *src, size_t len)
{
	int ret = -1;

	if (len == 0)
		goto out;
	if (len > 4096) {
		ret = E_RANGE;
		goto out;
	}
	r->text = malloc(len);
	if (r->text == NULL) {
		ret = E_NOMEM;
		goto out;
	}
	memcpy(r->text, src, len);
	r->len = len;
	ret = 0;
out:
	return ret;
}

/* Passes most codes on, through a variable. */
static int rec_open(struct rec *r, const char *src)
{
	int rc = rec_load(r, src, strlen(src));

	if (rc != 0)
		return rc;
	r->text[0] = 'x';
	return 0;
}

int only_minus_one(struct rec *r, const char *s)
{
	if (rec_open(r, s) == -1) // EXPECT: return-domain
		return -1;
	return 0;
}

int not_minus_one(struct rec *r, const char *s)
{
	int ok = 0;
	int rc;

	rc = rec_open(r, s);
	if (rc != -1) // EXPECT: return-domain
		ok = 1;
	return ok;
}

int common_exit(struct rec *r, const char *s)
{
	int result = -1;

	if (rec_open(r, s) == -1) // EXPECT: return-domain
		goto done;
	result = 0;
done:
	puts("done");
	return result;
}

void in_void_function(struct rec *r, const char *s)
{
	switch (rec_open(r, s)) { // EXPECT: return-domain
	case -1:
	case E_RANGE:
		return;
	}
	puts(r->text);
}

/* The result of one of two calls, tested at one place. */
int chained(struct rec *r, const char *s)
{
	int rc = rec_open(r, s);

	if (rc == 0)
		rc = rec_open(r, s + 1);
	if (rc == -1) // EXPECT: return-domain
		return -1;
	return 0;
}

int negative(struct rec *r, const char *s)
{
	if (rec_open(r, s) < 0)
		return -1;
	return 0;
}

int nonzero(struct rec *r, const char *s)
{
	if (rec_open(r, s))
		return -1;
	return 0;
}

int not_positive(struct rec *r, const char *s)
{
	if (rec_open(r, s) <= 0)
		return -1;
	return 0;
}

int each_code(struct rec *r, const char *s)
{
	int rc = rec_open(r, s);

	if (rc == -1)
		return -1;
	if (rc == E_RANGE || rc == E_NOMEM)
		return -4;
	return 0;
}

int passed_on(struct rec *r, const char *s)
{
	int rc = rec_open(r, s);

	if (rc == -1)
		puts("bad record");
	return rc;
}

int all_paths_fail(struct rec *r, const char *s)
{
	if (rec_open(r, s) == -1) {
		puts("bad record");
		return -1;
	}
	puts("other");
	return -1;
}

/* The wrapper leaves only -1, so testing for it is enough. */
static int rec_simple(struct rec *r, const char *s)
{
	int rc = rec_open(r, s);

	return rc < 0 ? -1 : 0;
}

static int rec_filtered(struct rec *r, const char *s)
{
	int rc = rec_open(r, s);

	if (rc == E_RANGE || rc == E_NOMEM)
		rc = -1;
	return rc;
}

int simple(struct rec *r, const char *s)
{
	if (rec_simple(r, s) == -1)
		return -1;
	if (rec_filtered(r, s) == -1)
		return -1;
	return 0;
}

/* errno as a negative code. */
static int read_all(int fd, char *buf, size_t n)
{
	ssize_t got = read(fd, buf, n);

	if (got < 0)
		return -5;
	if (got == 0)
		return -1;
	return 0;
}

int late_test(int fd, char *buf)
{
	int rc = read_all(fd, buf, 10);

	puts("read");
	if (rc == -1) // EXPECT: return-domain
		return -1;
	return 0;
}
