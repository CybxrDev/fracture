/* clock_gettime returns 0 or -1, so any test tells the two apart. */
#include <sys/types.h>
#include <grp.h>
#include <time.h>
#include <unistd.h>

time_t uptime(void)
{
	struct timespec ts;

	if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0 &&
	    clock_gettime(CLOCK_REALTIME, &ts) != 0)
		return time(NULL);
	return ts.tv_sec;
}

/* getgroups returns a count: -1 is not told apart from a positive one. */
int in_groups(gid_t *list, int max)
{
	int n = getgroups(max, list);

	if (n) // EXPECT: return-domain
		return 1;
	return 0;
}
