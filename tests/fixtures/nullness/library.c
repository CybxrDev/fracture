/* Library functions that never return NULL, or only for extreme input. */
#include <langinfo.h>
#include <locale.h>
#include <time.h>

int utf8(void)
{
	return nl_langinfo(CODESET)[0] == 'U';
}

/* An unknown locale is an ordinary failure. */
int is_c_locale(const char *name)
{
	return setlocale(LC_CTYPE, name)[0] == 'C'; // EXPECT: nullness
}

int year(time_t from_peer)
{
	return localtime(&from_peer)->tm_year; // EXPECT: nullness
}
