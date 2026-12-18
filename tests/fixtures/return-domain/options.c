/* Option parsing: -1 from getopt is the normal end, not a failure. */
#include <unistd.h>

/* Returns the index of the first operand, or -1. */
static int parse_flags(int argc, char **argv, int *all)
{
	int ch;

	optind = 1;
	while ((ch = getopt(argc, argv, "a")) != -1) {
		switch (ch) {
		case 'a':
			*all = 1;
			break;
		default:
			return -1;
		}
	}
	return optind;
}

int list(int argc, char **argv)
{
	int all = 0, first;

	if ((first = parse_flags(argc, argv, &all)) == -1)
		return -1;
	return argc - first + all;
}

/* Like the above, but operands are refused with a code of their own. */
static int parse_only_flags(int argc, char **argv, int *all)
{
	int ch;

	optind = 1;
	while ((ch = getopt(argc, argv, "a")) != -1) {
		switch (ch) {
		case 'a':
			*all = 1;
			break;
		default:
			return -1;
		}
	}
	if (optind < argc)
		return -2;
	return 0;
}

int show(int argc, char **argv)
{
	int all = 0;

	if (parse_only_flags(argc, argv, &all) == -1) // EXPECT: return-domain
		return -1;
	return 0;
}

int main(int argc, char **argv)
{
	int ch, verbose = 0;

	while ((ch = getopt(argc, argv, "v")) != -1) {
		switch (ch) {
		case 'v':
			verbose++;
			break;
		default:
			return 1;
		}
	}
	return list(argc, argv) + show(argc, argv) + verbose;
}
