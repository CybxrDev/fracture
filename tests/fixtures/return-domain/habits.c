/* Whether many who miss a code are wrong, or the code is no failure. */
#include <stdio.h>

int read_item(FILE *f)
{
	int c = getc(f);

	if (c == EOF)
		return -1;
	if (c == '#')
		return -2;
	return c;
}

int read_part(FILE *f)
{
	int c = getc(f);

	if (c == EOF)
		return -1;
	if (c == '%')
		return -2;
	return c;
}

int use(int c);

int misses1(FILE *f)
{
	int c = read_item(f);

	if (c == -1) // EXPECT: return-domain
		return -1;
	return use(c);
}

int misses2(FILE *f)
{
	int c = read_item(f);

	if (c == -1) // EXPECT: return-domain
		return -1;
	return use(c);
}

int misses3(FILE *f)
{
	int c = read_item(f);

	if (c == -1) // EXPECT: return-domain
		return -1;
	return use(c);
}

int misses4(FILE *f)
{
	int c = read_item(f);

	if (c == -1) // EXPECT: return-domain
		return -1;
	return use(c);
}

int misses5(FILE *f)
{
	int c = read_item(f);

	if (c == -1) // EXPECT: return-domain
		return -1;
	return use(c);
}

int misses6(FILE *f)
{
	int c = read_item(f);

	if (c == -1) // EXPECT: return-domain
		return -1;
	return use(c);
}

int sees(FILE *f)
{
	int c = read_item(f);

	if (c < 0)
		return -1;
	return use(c);
}

int forgets1(FILE *f)
{
	int c = read_part(f);

	if (c == -1) // EXPECT: return-domain
		return -1;
	return use(c);
}

int forgets2(FILE *f)
{
	int c = read_part(f);

	if (c == -1) // EXPECT: return-domain
		return -1;
	return use(c);
}

int forgets3(FILE *f)
{
	int c = read_part(f);

	if (c == -1) // EXPECT: return-domain
		return -1;
	return use(c);
}

int forgets4(FILE *f)
{
	int c = read_part(f);

	if (c == -1) // EXPECT: return-domain
		return -1;
	return use(c);
}

int sees1(FILE *f)
{
	int c = read_part(f);

	if (c < 0)
		return -1;
	return use(c);
}

int sees2(FILE *f)
{
	int c = read_part(f);

	if (c < 0)
		return -1;
	return use(c);
}

int sees3(FILE *f)
{
	int c = read_part(f);

	if (c < 0)
		return -1;
	return use(c);
}

int sees4(FILE *f)
{
	int c = read_part(f);

	if (c < 0)
		return -1;
	return use(c);
}

int sees5(FILE *f)
{
	int c = read_part(f);

	if (c < 0)
		return -1;
	return use(c);
}

int sees6(FILE *f)
{
	int c = read_part(f);

	if (c < 0)
		return -1;
	return use(c);
}

int kind_of(int c);

/* Failures are positive. What else it returns is not known. */
int read_code(FILE *f)
{
	int c = getc(f);

	if (c == EOF)
		return 4;
	return kind_of(c);
}

int mistakes1(FILE *f)
{
	int r = read_code(f);

	if (r < 0) // EXPECT: return-domain
		return -1;
	return 0;
}

int mistakes2(FILE *f)
{
	int r = read_code(f);

	if (r < 0) // EXPECT: return-domain
		return -1;
	return 0;
}

int mistakes3(FILE *f)
{
	int r = read_code(f);

	if (r < 0) // EXPECT: return-domain
		return -1;
	return 0;
}

int mistakes4(FILE *f)
{
	int r = read_code(f);

	if (r < 0) // EXPECT: return-domain
		return -1;
	return 0;
}

int mistakes5(FILE *f)
{
	int r = read_code(f);

	if (r < 0) // EXPECT: return-domain
		return -1;
	return 0;
}

int compares1(FILE *f)
{
	int r = read_code(f);

	if (r != 0)
		return -1;
	return 0;
}

int compares2(FILE *f)
{
	int r = read_code(f);

	if (r != 0)
		return -1;
	return 0;
}

int compares3(FILE *f)
{
	int r = read_code(f);

	if (r != 0)
		return -1;
	return 0;
}

int compares4(FILE *f)
{
	int r = read_code(f);

	if (r != 0)
		return -1;
	return 0;
}

int compares5(FILE *f)
{
	int r = read_code(f);

	if (r != 0)
		return -1;
	return 0;
}

int compares6(FILE *f)
{
	int r = read_code(f);

	if (r != 0)
		return -1;
	return 0;
}

int compares7(FILE *f)
{
	int r = read_code(f);

	if (r != 0)
		return -1;
	return 0;
}
