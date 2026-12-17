/* NULL from an ordinary path travels through two wrappers. */
#include <stddef.h>

struct entry { int key; int value; };
static struct entry table[4];

static struct entry *find(int key)
{
	int i;

	for (i = 0; i < 4; i++)
		if (table[i].key == key)
			return &table[i];
	return NULL;
}

static struct entry *lookup(int key)
{
	struct entry *e = find(key + 1);

	return e;
}

struct entry *lookup_default(int key)
{
	return key ? lookup(key) : lookup(1);
}

int unchecked(int key)
{
	struct entry *e = lookup_default(key);

	return e->value; // EXPECT: nullness
}

int unchecked_nested(int key)
{
	return lookup(key)->value; // EXPECT: nullness
}

int checked(int key)
{
	struct entry *e = lookup_default(key);

	if (!e)
		return -1;
	return e->value;
}

int checked_in_condition(int key)
{
	struct entry *e;

	if ((e = lookup(key)) == NULL || e->value < 0)
		return -1;
	return e->value;
}

int checked_through_flag(int key)
{
	struct entry *e = lookup(key);
	int ok = e != NULL;

	if (!ok)
		return -1;
	return e->value;
}

int reassigned(int key)
{
	struct entry *e = lookup(key);

	if (e == NULL)
		e = &table[0];
	return e->value;
}

int only_address(int key)
{
	struct entry *e = lookup(key);
	int *v = &e->value;

	return v != NULL;
}
