/* Whether many who use what one function frees are wrong, or it is
 * misunderstood. */
#include <stdlib.h>

struct pool {
	int kept;
	void *spare;
};

struct item {
	int value;
};

static int broken;

/* Gives the item back; says so if that did not work, and nobody listens. */
int give_back(struct pool *p, struct item *i)
{
	if (broken)
		return -1;
	free(i);
	return p->kept;
}

int hand_in(struct pool *p, struct item *i)
{
	if (broken)
		return -1;
	free(i);
	return p->kept;
}

int many1(struct pool *p, struct item *i)
{
	give_back(p, i);
	return i->value + 1; // EXPECT: lifetime
}

int many2(struct pool *p, struct item *i)
{
	give_back(p, i);
	return i->value + 2; // EXPECT: lifetime
}

int many3(struct pool *p, struct item *i)
{
	give_back(p, i);
	return i->value + 3; // EXPECT: lifetime
}

int many4(struct pool *p, struct item *i)
{
	give_back(p, i);
	return i->value + 4; // EXPECT: lifetime
}

int many5(struct pool *p, struct item *i)
{
	give_back(p, i);
	return i->value + 5; // EXPECT: lifetime
}

int many6(struct pool *p, struct item *i)
{
	give_back(p, i);
	return i->value + 6; // EXPECT: lifetime
}

int many7(struct pool *p, struct item *i)
{
	give_back(p, i);
	return i->value + 7; // EXPECT: lifetime
}

int few1(struct pool *p, struct item *i)
{
	hand_in(p, i);
	return i->value + 1; // EXPECT: lifetime
}

int few2(struct pool *p, struct item *i)
{
	hand_in(p, i);
	return i->value + 2; // EXPECT: lifetime
}

/* Nothing to misunderstand here. */
void drop(void *p)
{
	free(p);
}

int drops1(struct item *i)
{
	drop(i);
	return i->value + 1; // EXPECT: lifetime
}

int drops2(struct item *i)
{
	drop(i);
	return i->value + 2; // EXPECT: lifetime
}

int drops3(struct item *i)
{
	drop(i);
	return i->value + 3; // EXPECT: lifetime
}

int drops4(struct item *i)
{
	drop(i);
	return i->value + 4; // EXPECT: lifetime
}

int drops5(struct item *i)
{
	drop(i);
	return i->value + 5; // EXPECT: lifetime
}

int drops6(struct item *i)
{
	drop(i);
	return i->value + 6; // EXPECT: lifetime
}
