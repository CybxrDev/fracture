/* Allocation failure, with and without wrappers that never return NULL. */
#include <stdio.h>
#include <stdlib.h>

struct node { struct node *next; int v; };

static void die(const char *msg)
{
	fprintf(stderr, "%s\n", msg);
	exit(1);
}

static void *xmalloc(size_t n)
{
	void *p = malloc(n);

	if (p == NULL)
		die("out of memory");
	return p;
}

struct node *new_node(int v)
{
	struct node *n = malloc(sizeof(*n));

	n->v = v; // EXPECT: nullness
	return n;
}

struct node *new_node_safe(int v)
{
	struct node *n = xmalloc(sizeof(*n));

	n->v = v;
	return n;
}

int push(struct node **head, int v)
{
	struct node *n = malloc(sizeof(*n));

	if (__builtin_expect(!n, 0))
		return -1;
	n->v = v;
	n->next = *head;
	*head = n;
	return 0;
}
