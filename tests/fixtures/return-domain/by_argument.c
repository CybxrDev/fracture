/* Failures that depend on an argument, and calls that rule them out. */
#include <stddef.h>

struct list { int n; };

struct list *find(int);
int tag(void);
void lost(void);

/* -1 only for NULL. */
int count(const struct list *l)
{
	if (l == NULL)
		return -1;
	return l->n;
}

/* 1 on success, 0 on failure, -1 if absent and that is allowed. */
int element(int want, int opt)
{
	if (tag() != want) {
		if (opt)
			return -1;
		return 0;
	}
	return 1;
}

/* The test is on a new value, not on the caller's argument. */
int count_other(struct list *l)
{
	l = find(l->n);
	if (l == NULL)
		return -1;
	return l->n;
}

/* A second way to fail does not depend on the argument. */
int count_ready(const struct list *l)
{
	if (l == NULL)
		return -1;
	if (tag())
		return -1;
	return l->n;
}

int tested(int k)
{
	struct list *l = find(k);

	if (l == NULL)
		return 0;
	if (count(l) == 0)
		return 0;
	return 1;
}

int tested_at_once(int k)
{
	struct list *l = find(k);

	if (!l || !count(l))
		return 0;
	return 1;
}

int not_tested(int k)
{
	struct list *l = find(k);

	if (count(l) == 0) // EXPECT: return-domain
		return 0;
	return 1;
}

int must_be_there(void)
{
	if (!element(4, 0))
		return 0;
	return 1;
}

int may_be_missing(void)
{
	if (!element(4, 1)) // EXPECT: return-domain
		return 0;
	return 1;
}

int up_to_the_caller(int opt)
{
	if (!element(4, opt)) // EXPECT: return-domain
		return 0;
	return 1;
}

int tested_but_replaced(int k)
{
	struct list *l = find(k);

	if (l == NULL)
		return 0;
	if (count_other(l) == 0) // EXPECT: return-domain
		return 0;
	return 1;
}

int tested_but_not_ready(int k)
{
	struct list *l = find(k);

	if (l == NULL)
		return 0;
	if (count_ready(l) == 0) // EXPECT: return-domain
		return 0;
	return 1;
}
