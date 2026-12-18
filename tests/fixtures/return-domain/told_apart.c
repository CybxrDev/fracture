/* A failure no test names, but which is already told apart from success. */
#include <stdio.h>
#include <stdlib.h>

int lookup(const char *name, int *out)
{
	if (name[0] == '\0')
		return -1;
	if (name[0] == '-')
		return -2;
	if (name[0] == '#')
		return -3;
	*out = name[0];
	return 0;
}

static void die(const char *why)
{
	fprintf(stderr, "%s\n", why);
	exit(1);
}

/* The outer test catches everything; the inner one picks the message. All
 * codes but one end the program. */
int read_config(const char *name)
{
	int value = 0, r;

	if ((r = lookup(name, &value)) != 0) {
		if (r != -3)
			die("bad name");
	}
	return value;
}

/* The mismatch next to it: -2 and -3 pass for success. */
int check_name(const char *name)
{
	int value;

	if (lookup(name, &value) == -1) // EXPECT: return-domain
		die("empty name");
	return 0;
}

/* A loop that never ends is not the end of the program. */
int serve(const char *name)
{
	int value = 0;

	if (lookup(name, &value) == -1) // EXPECT: return-domain
		die("empty name");
	for (;;)
		printf("%d\n", value);
}
