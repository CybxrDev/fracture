/* Functions that answer 1, 0 or -1 for "yes", "no" and "bad pattern". */
#include <stdlib.h>
#include <string.h>

/* Two strings, but not an ordering: neither is found to be greater. */
int match_list(const char *name, const char *list)
{
	char *copy, *rest, *item;
	int ret = 0;

	if ((copy = rest = strdup(list)) == NULL)
		return -1;
	/* NULL from strsep is the end of the list, not a failure. */
	while ((item = strsep(&rest, ",")) != NULL) {
		if (*item == '\0') {
			ret = -1;
			break;
		}
		if (name != NULL && strcmp(name, item) == 0)
			ret = 1;
	}
	free(copy);
	return ret;
}

int is_listed(const char *name, const char *list)
{
	if (match_list(name, list) == 1)
		return 1;
	return 0;
}

int add_pattern(const char *list)
{
	if (match_list(NULL, list) != 0)
		exit(1);
	return 0;
}

int match_or_fail(const char *name, const char *list)
{
	int r = match_list(name, list);

	if (r == -1)
		exit(1);
	return r == 0 ? 0 : 1;
}

/* The mismatch next to it: a bad pattern counts as a match. */
int allowed(const char *name, const char *list)
{
	if (!match_list(name, list)) // EXPECT: return-domain
		return 0;
	return 1;
}

/* This one does order its arguments, so -1 is an answer. */
int compare(const char *a, const char *b)
{
	size_t la = strlen(a), lb = strlen(b);

	if (la == lb)
		return 0;
	return la > lb ? 1 : -1;
}

int differs(const char *a, const char *b)
{
	if (compare(a, b))
		return 1;
	return 0;
}
