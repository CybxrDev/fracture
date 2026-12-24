/* A buffer that starts on the stack: only a later one is reallocated, and only
 * the first is copied from. */
#include <stdlib.h>
#include <string.h>

char *grows(const char *text, size_t length, char *own, size_t room)
{
	char *result = own;
	size_t used = 0;

	while (used < length) {
		if (used == room) {
			char *memory;

			room *= 2;
			if (result == own)
				memory = malloc(room);
			else
				memory = realloc(result, room);
			if (!memory)
				return NULL;
			if (result == own)
				memcpy(memory, result, used);
			result = memory;
		}
		result[used] = text[used];
		used++;
	}
	return result;
}

/* The test is the wrong way round. */
char *copies_the_other(const char *text, size_t length, char *own, size_t room)
{
	char *result = own;
	size_t used = 0;

	while (used < length) {
		if (used == room) {
			char *memory;

			room *= 2;
			if (result == own)
				memory = malloc(room);
			else
				memory = realloc(result, room);
			if (!memory)
				return NULL;
			if (result != own)
				memcpy(memory, result, used); // EXPECT: lifetime
			result = memory;
		}
		result[used] = text[used];
		used++;
	}
	return result;
}

struct args {
	int *list;
	int count;
	int first[4];
};

int add(struct args *a, int value)
{
	if (a->count % 4 == 0) {
		int *memory = a->list != a->first ? realloc(a->list, 2 * a->count * sizeof(int))
						  : malloc(2 * a->count * sizeof(int));

		if (!memory)
			return -1;
		if (a->list == a->first)
			memcpy(memory, a->list, a->count * sizeof(int));
		a->list = memory;
	}
	a->list[a->count++] = value;
	return 0;
}

/* Tested against something else. */
int add_badly(struct args *a, int *spare, int value)
{
	if (a->count % 4 == 0) {
		int *memory = a->list != a->first ? realloc(a->list, 2 * a->count * sizeof(int))
						  : malloc(2 * a->count * sizeof(int));

		if (!memory)
			return -1;
		if (a->list != spare)
			memcpy(memory, a->list, a->count * sizeof(int)); // EXPECT: lifetime
		a->list = memory;
	}
	a->list[a->count++] = value;
	return 0;
}
