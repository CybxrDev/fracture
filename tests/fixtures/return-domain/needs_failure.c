/* The same mistake twice. The peer decides whether `recv` fails; `fork` only
   fails if the system runs out of something. */
#include <sys/socket.h>
#include <sys/types.h>
#include <unistd.h>

int in_parent(void)
{
	if (fork()) // EXPECT: return-domain
		return 0;
	return -1;
}

int has_more(int s, char *buf)
{
	if (recv(s, buf, 1, 0)) // EXPECT: return-domain
		return 0;
	return -1;
}

int in_parent_checked(void)
{
	pid_t p = fork();

	if (p < 0)
		return -1;
	if (p)
		return 0;
	return -1;
}

int has_more_checked(int s, char *buf)
{
	if (recv(s, buf, 1, 0) > 0)
		return 0;
	return -1;
}
