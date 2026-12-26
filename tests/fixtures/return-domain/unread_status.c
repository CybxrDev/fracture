/* Callbacks that are told how it went, and one that does not look. */
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

struct job {
	char data[64];
	int error;
	int (*done)(struct job *, int *error);
	void (*closed)(struct job *, int status);
	void (*seen)(struct job *, int error);
};

/* Writes what was read, or what was in the buffer if nothing was. */
static int copy_done(struct job *j, int *error) // EXPECT: return-domain
{
	return (int)write(1, j->data, sizeof(j->data));
}

static int print_done(struct job *j, int *error)
{
	if (*error) {
		fprintf(stderr, "failed: %d\n", *error);
		return -1;
	}
	return (int)write(2, j->data, sizeof(j->data));
}

static int count_done(struct job *j, int *error)
{
	static int good;

	if (*error == 0)
		good++;
	return good;
}

/* Nobody reads it: it is of no use. */
static void closed_one(struct job *j, int status)
{
	write(1, j->data, 1);
}

static void closed_two(struct job *j, int status)
{
	write(2, j->data, 1);
}

/* Only called when all is well. */
static void seen_one(struct job *j, int error)
{
	write(1, j->data, 1);
}

static void seen_two(struct job *j, int error)
{
	if (!error)
		write(2, j->data, 1);
}

void finish(struct job *j)
{
	int error = j->error;

	if (j->done(j, &error) < 0)
		j->error = error;
	if (error == 0)
		j->seen(j, 0);
	j->closed(j, error);
}

void start(struct job *j, int which)
{
	if (which == 0) {
		j->done = copy_done;
		j->closed = closed_one;
		j->seen = seen_one;
	} else if (which == 1) {
		j->done = print_done;
		j->closed = closed_two;
		j->seen = seen_two;
	} else {
		j->done = count_done;
	}
}
