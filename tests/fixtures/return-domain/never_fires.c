/* Tests for a negative result of functions that report failure otherwise. */
#include <fcntl.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

/* 1 on success, 0 on failure. */
static int store(const char *path, const char *data, size_t n)
{
	int fd = open(path, O_WRONLY);

	if (fd == -1)
		return 0;
	if (write(fd, data, n) == -1) {
		close(fd);
		return 0;
	}
	close(fd);
	return 1;
}

int store_negative(const char *p)
{
	if (store(p, "x", 1) < 0) // EXPECT: return-domain
		return -1;
	return 0;
}

int store_ok(const char *p)
{
	if (!store(p, "x", 1))
		return -1;
	if (store(p, "y", 1) == 0)
		return -1;
	if (store(p, "z", 1) != 1)
		return -1;
	return 0;
}

/* 0 on success, positive codes on failure. */
static int start(const char *path, char **out)
{
	int fd = open(path, O_RDONLY);

	if (fd < 0)
		return 1;
	*out = malloc(10);
	if (!*out)
		return 2;
	return 0;
}

int start_negative(const char *p, char **out)
{
	if (start(p, out) == -1) // EXPECT: return-domain
		return -1;
	return 0;
}

int start_first(const char *p, char **out)
{
	if (start(p, out) == 1) // EXPECT: return-domain
		return -1;
	return 0;
}

int start_ok(const char *p, char **out)
{
	if (start(p, out) != 0)
		return -1;
	return start(p, out) > 0 ? -1 : 0;
}

static void *work(void *arg)
{
	return arg;
}

int spawn(pthread_t *t)
{
	if (pthread_create(t, NULL, work, NULL) < 0) // EXPECT: return-domain
		return -1;
	return 0;
}

int spawn_ok(pthread_t *t)
{
	if (pthread_create(t, NULL, work, NULL) != 0)
		return -1;
	return 0;
}

/* A count is never negative: a needless test, not a wrong one. */
static int count(const char *s)
{
	int n = 0;

	while (*s++)
		n++;
	return n;
}

static int always_fine(const char *s)
{
	puts(s);
	return 0;
}

int defensive(const char *s)
{
	if (count(s) < 0)
		return -1;
	if (always_fine(s) == -1)
		return -1;
	return 0;
}
