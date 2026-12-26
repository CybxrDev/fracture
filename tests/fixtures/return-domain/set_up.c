/* A function that sets something up can fail, and its caller goes on with what it should have set. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>

struct link {
	int fd;
	int state;
	char *name;
	size_t size;
};

enum { DOWN, UP, TRUSTED };

/* Sets nothing if it fails. */
static int measure(const char *path, size_t *size)
{
	int fd = open(path, O_RDONLY);

	if (fd < 0)
		return -1;
	*size = (size_t)lseek(fd, 0, SEEK_END);
	close(fd);
	return 0;
}

void *load(const char *path)
{
	size_t size;

	measure(path, &size); // EXPECT: return-domain
	return malloc(size + 1);
}

void *load_checked(const char *path)
{
	size_t size;

	if (measure(path, &size) < 0)
		return NULL;
	return malloc(size + 1);
}

/* A default is in place. */
void *load_or_guess(const char *path)
{
	size_t size = 0;

	measure(path, &size);
	if (size == 0)
		return NULL;
	return malloc(size + 1);
}

/* The result is not used: nothing was relied on. */
void probe(const char *path)
{
	size_t size;

	measure(path, &size);
	puts("probed");
}

/* Through a structure, with one place where the function ends. */
static int name_it(struct link *l, const char *from)
{
	int ret = -1;
	char *copy;

	if (strlen(from) > 100)
		goto out;
	copy = strdup(from);
	if (!copy)
		goto out;
	l->name = copy;
	ret = 0;
out:
	return ret;
}

size_t greet(const char *from)
{
	struct link l;

	name_it(&l, from); // EXPECT: return-domain
	return strlen(l.name);
}

size_t greet_politely(const char *from)
{
	struct link l;

	l.name = NULL;
	name_it(&l, from);
	return l.name ? strlen(l.name) : 0;
}

/* One failure leaves the link up, the others take it down again. */
static void take_down(struct link *l)
{
	if (l->state != DOWN) {
		close(l->fd);
		l->state = DOWN;
	}
}

static int bring_up(struct link *l, const char *path)
{
	char c;

	l->fd = open(path, O_RDWR);
	if (l->fd < 0)
		return -1;
	l->state = UP;
	if (read(l->fd, &c, 1) != 1) {
		take_down(l);
		return -1;
	}
	if (c != '+')
		goto fail;
	return 0;
fail:
	puts("refused");
	return -1;
}

int talk(struct link *l, const char *path)
{
	if (l->state == DOWN)
		bring_up(l, path); // EXPECT: return-domain
	if (l->state == UP)
		return (int)write(l->fd, "secret", 6);
	return -1;
}

int talk_carefully(struct link *l, const char *path)
{
	if (l->state == DOWN && bring_up(l, path) < 0)
		return -1;
	if (l->state == UP)
		return (int)write(l->fd, "secret", 6);
	return -1;
}

/* Every failure takes it down: the state tells enough. */
static int bring_up_or_down(struct link *l, const char *path)
{
	char c;

	l->fd = open(path, O_RDWR);
	if (l->fd < 0)
		return -1;
	l->state = UP;
	if (read(l->fd, &c, 1) != 1 || c != '+') {
		take_down(l);
		return -1;
	}
	return 0;
}

int talk_by_state(struct link *l, const char *path)
{
	if (l->state == DOWN)
		bring_up_or_down(l, path);
	if (l->state == UP)
		return (int)write(l->fd, "secret", 6);
	return -1;
}

/* Opened if need be, and then used although that may not have worked. */
static FILE *report;

static int open_report(const char *path)
{
	if (strlen(path) > 100)
		return -1;
	report = fopen(path, "a");
	return report ? 0 : -1;
}

void start_report(const char *path)
{
	if (!report)
		open_report(path); // EXPECT: return-domain
	fprintf(report, "started\n");
}

void try_report(const char *path)
{
	if (!report)
		open_report(path);
	if (report)
		fprintf(report, "started\n");
}
