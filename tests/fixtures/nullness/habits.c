/* Whether many who skip a check are wrong, or the check is not needed. */

#include <stdio.h>

struct object {
	int kind;
	int *data;
};

/* Nearly nobody checks: the kind is known where it is called. */
int *data_of(struct object *o)
{
	if (o->kind != 1)
		return 0;
	return o->data;
}

/* Most check. */
int *part_of(struct object *o)
{
	if (o->kind != 2)
		return 0;
	return o->data;
}

int trusts1(struct object *o)
{
	return data_of(o)[1]; // EXPECT: nullness
}

int trusts2(struct object *o)
{
	return data_of(o)[2]; // EXPECT: nullness
}

int trusts3(struct object *o)
{
	return data_of(o)[3]; // EXPECT: nullness
}

int trusts4(struct object *o)
{
	return data_of(o)[4]; // EXPECT: nullness
}

int trusts5(struct object *o)
{
	return data_of(o)[5]; // EXPECT: nullness
}

int trusts6(struct object *o)
{
	return data_of(o)[6]; // EXPECT: nullness
}

int asks(struct object *o)
{
	int *d = data_of(o);

	return d ? *d : 0;
}

int asks_too(struct object *o)
{
	int *d = data_of(o);

	return d ? d[1] : 0;
}

int forgets1(struct object *o)
{
	return part_of(o)[1]; // EXPECT: nullness
}

int forgets2(struct object *o)
{
	return part_of(o)[2]; // EXPECT: nullness
}

int forgets3(struct object *o)
{
	return part_of(o)[3]; // EXPECT: nullness
}

int forgets4(struct object *o)
{
	return part_of(o)[4]; // EXPECT: nullness
}

int checks1(struct object *o)
{
	int *d = part_of(o);

	return d ? d[1] : 0;
}

int checks2(struct object *o)
{
	int *d = part_of(o);

	return d ? d[2] : 0;
}

int checks3(struct object *o)
{
	int *d = part_of(o);

	return d ? d[3] : 0;
}

int checks4(struct object *o)
{
	int *d = part_of(o);

	return d ? d[4] : 0;
}

int checks5(struct object *o)
{
	int *d = part_of(o);

	return d ? d[5] : 0;
}

/* Nearly nobody checks, but it can fail for all of them. */
int *read_next(FILE *f)
{
	static int value[8];
	int c = getc(f);

	if (c == EOF)
		return 0;
	value[0] = c;
	return value;
}

int hopes1(FILE *f)
{
	int *d = read_next(f);

	return d[0]; // EXPECT: nullness
}

int hopes2(FILE *f)
{
	int *d = read_next(f);

	return d[1]; // EXPECT: nullness
}

int hopes3(FILE *f)
{
	int *d = read_next(f);

	return d[2]; // EXPECT: nullness
}

int hopes4(FILE *f)
{
	int *d = read_next(f);

	return d[3]; // EXPECT: nullness
}

int hopes5(FILE *f)
{
	int *d = read_next(f);

	return d[4]; // EXPECT: nullness
}

int does_not_hope(FILE *f)
{
	int *d = read_next(f);

	return d ? d[0] : 0;
}
