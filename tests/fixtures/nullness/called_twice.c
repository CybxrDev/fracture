/* A lookup that was checked by making it, and is then made again. */
#include <string.h>

struct driver {
	int kind;
	int uses;
	void (*start)(void);
	struct driver *next;
};

static struct driver *drivers;
static int calls;

struct driver *find_driver(int kind)
{
	struct driver *d;

	for (d = drivers; d; d = d->next)
		if (d->kind == kind)
			return d;
	return 0;
}

#define HAS(kind, op) (find_driver(kind) && find_driver(kind)->op)
#define RUN(kind, op) (*find_driver(kind)->op)

void start_if_there(void)
{
	if (HAS(1, start))
		RUN(1, start)();
}

/* The check is about another one. */
void start_the_wrong_one(void)
{
	if (HAS(1, start))
		RUN(2, start)(); // EXPECT: nullness
}

/* What the lookup reads was changed in between. */
void drop_all(void);

void start_too_late(void)
{
	if (!find_driver(3))
		return;
	drivers = 0;
	find_driver(3)->uses++; // EXPECT: nullness
}

void start_after_a_change(void)
{
	if (!find_driver(4))
		return;
	drop_all();
	find_driver(4)->uses++; // EXPECT: nullness
}

/* This changes nothing the lookup reads. */
void counts_in_between(void)
{
	if (!find_driver(5))
		return;
	calls++;
	find_driver(5)->uses++;
	find_driver(5)->uses++;
}

/* The variable says something else the second time. */
void moves_on(int kind)
{
	if (!find_driver(kind))
		return;
	kind++;
	find_driver(kind)->uses++; // EXPECT: nullness
}

/* Checked on one way only. */
void sometimes(int kind, int sure)
{
	if (!sure && !find_driver(kind))
		return;
	find_driver(kind)->uses++; // EXPECT: nullness
}

/* By name, compared by a library function. */
struct option {
	const char *name;
	const char *value;
	struct option *next;
};

static struct option *options;

struct option *find_option(const char *name)
{
	struct option *o;

	for (o = options; o; o = o->next)
		if (!strcmp(o->name, name))
			return o;
	return 0;
}

int length(void)
{
	return find_option("length") ? find_option("length")->value[0] : 0;
}

int width(void)
{
	return find_option("length") ? find_option("width")->value[0] : 0; // EXPECT: nullness
}

/* Not a lookup: the second call takes the next one. */
struct driver *take(void)
{
	struct driver *d = drivers;

	if (d)
		drivers = d->next;
	return d;
}

void takes_two(void)
{
	if (take())
		take()->uses++; // EXPECT: nullness
}
