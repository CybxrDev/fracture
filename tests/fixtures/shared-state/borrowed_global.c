/* A lock of the whole program, held by callers of a helper that works on any
 * list: it protects their lists, not all lists. */
#include <pthread.h>
#include <stdlib.h>

struct node {
	struct node *next;
	int value;
};

struct list {
	struct node *head;
	int length;
};

struct session {
	struct list events;
};

static pthread_mutex_t big_lock = PTHREAD_MUTEX_INITIALIZER;
static struct session *sessions[16];

void push(struct list *l, struct node *n)
{
	n->next = l->head;
	l->head = n;
	l->length++;
}

void add_event(int i, struct node *n)
{
	pthread_mutex_lock(&big_lock);
	push(&sessions[i]->events, n);
	pthread_mutex_unlock(&big_lock);
}

void add_two(int i, struct node *n, struct node *m)
{
	pthread_mutex_lock(&big_lock);
	push(&sessions[i]->events, n);
	push(&sessions[i]->events, m);
	pthread_mutex_unlock(&big_lock);
}

void add_first(struct node *n)
{
	pthread_mutex_lock(&big_lock);
	push(&sessions[0]->events, n);
	pthread_mutex_unlock(&big_lock);
}

/* A list that belongs to whoever called. */
void parse(struct list *mine, struct node *n)
{
	push(mine, n);
}

/* These use the counter themselves: it is theirs to protect. */
struct stats {
	int hits;
};

static struct stats *stats;

void hit(void)
{
	pthread_mutex_lock(&big_lock);
	stats->hits++;
	pthread_mutex_unlock(&big_lock);
}

void miss(void)
{
	pthread_mutex_lock(&big_lock);
	stats->hits--;
	pthread_mutex_unlock(&big_lock);
}

void reset(void)
{
	pthread_mutex_lock(&big_lock);
	stats->hits = 0;
	pthread_mutex_unlock(&big_lock);
}

void sneak(void)
{
	stats->hits += 2; // EXPECT: shared-state
}

/* One table, and helpers that leave the lock to their callers. */
static int slots[16];

static void set_slot(int i, int v)
{
	slots[i] = v;
}

void open_slot(int i)
{
	pthread_mutex_lock(&big_lock);
	set_slot(i, 1);
	pthread_mutex_unlock(&big_lock);
}

void close_slot(int i)
{
	pthread_mutex_lock(&big_lock);
	set_slot(i, 0);
	pthread_mutex_unlock(&big_lock);
}

void swap_slots(int i, int j)
{
	pthread_mutex_lock(&big_lock);
	set_slot(i, 0);
	set_slot(j, 1);
	pthread_mutex_unlock(&big_lock);
}

void forget_slot(int i)
{
	slots[i] = -1; // EXPECT: shared-state
}

/* A log with a lock of its own, used by those who hold the big one. */
static pthread_mutex_t log_lock = PTHREAD_MUTEX_INITIALIZER;
static int lines;

void note(void)
{
	pthread_mutex_lock(&log_lock);
	lines++;
	pthread_mutex_unlock(&log_lock);
}

void noted_open(int i)
{
	pthread_mutex_lock(&big_lock);
	note();
	set_slot(i, 1);
	note();
	pthread_mutex_unlock(&big_lock);
}

void noted_close(int i)
{
	pthread_mutex_lock(&big_lock);
	note();
	set_slot(i, 0);
	note();
	pthread_mutex_unlock(&big_lock);
}

void noted_nothing(void)
{
	note();
}

static void *worker(void *arg)
{
	hit();
	return arg;
}

int start(void)
{
	pthread_t t;

	return pthread_create(&t, NULL, worker, NULL);
}
