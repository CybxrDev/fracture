/* What a function returns, or needs, often depends on a flag or a length. */
#include <stddef.h>
#include <stdio.h>
#include <string.h>

#define ECHO		0x1
#define ALLOW_EOF	0x2

char *ask(const char *prompt, int flags)
{
	static char buf[80];

	if (flags & ECHO)
		printf("%s", prompt);
	if (fgets(buf, sizeof(buf), stdin) == NULL) {
		if (flags & ALLOW_EOF)
			return NULL;
		buf[0] = '\0';
	}
	return buf;
}

char *ask_quietly(int flags)
{
	return ask("", flags & ~ECHO);
}

int without_flag(void)
{
	return ask("name", 0)[0];
}

int one_of_two(int echo)
{
	int flags = 0;

	if (echo)
		flags |= ECHO;
	return ask("name", flags)[0];
}

int through_wrapper(void)
{
	return ask_quietly(ECHO)[0];
}

int with_flag(void)
{
	return ask("name", ECHO | ALLOW_EOF)[0]; // EXPECT: nullness
}

int maybe_with_flag(int eof)
{
	int flags = ECHO;

	if (eof)
		flags |= ALLOW_EOF;
	return ask("name", flags)[0]; // EXPECT: nullness
}

int unknown_flag(int flags)
{
	return ask("name", flags)[0]; // EXPECT: nullness
}

int with_flag_through_wrapper(void)
{
	return ask_quietly(ALLOW_EOF)[0]; // EXPECT: nullness
}
