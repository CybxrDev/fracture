/* Fields that are NULL in a new object, tested by most and used by some without a look. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct node {
	int kind;
	char *name;
	char *value;
	struct node *next;
};

static struct node *new_node(const char *name)
{
	struct node *n = malloc(sizeof(*n));

	if (!n)
		return NULL;
	memset(n, 0, sizeof(*n));
	n->name = strdup(name);
	if (!n->name) {
		free(n);
		return NULL;
	}
	return n;
}

struct node *make(const char *name, int kind)
{
	struct node *n = new_node(name);

	if (n)
		n->kind = kind;
	return n;
}

int set_value(struct node *n, const char *value)
{
	char *copy = strdup(value);

	if (!copy)
		return -1;
	free(n->value);
	n->value = copy;
	return 0;
}

size_t value_length(const struct node *n)
{
	return n->value ? strlen(n->value) : 0;
}

void print(const struct node *n)
{
	if (n->value)
		puts(n->value);
}

int is_empty(const struct node *n)
{
	return n->value == NULL || n->value[0] == '\0';
}

int same(const struct node *a, const struct node *b)
{
	return strcmp(a->name, b->name) == 0 &&
	       strcmp(a->value, b->value) == 0; // EXPECT: nullness
}

/* Its only caller has looked. */
static int starts_with(const struct node *n, char c)
{
	return strchr(n->value, c) == n->value;
}

int is_option(const struct node *n)
{
	return n->value && starts_with(n, '-');
}

int same_or_empty(const struct node *a, const struct node *b)
{
	if (!a->value || !b->value)
		return a->value == b->value;
	return strcmp(a->value, b->value) == 0;
}
