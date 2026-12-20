/* Negative results that mean "not yet", beside ones that mean failure. */
#include <fcntl.h>
#include <unistd.h>

#define OK 0
#define ERROR -1
#define AGAIN -2
#define END -3

int ready(void);

/* ERROR after a failure. AGAIN is a status: nothing has failed. */
static int step(int fd)
{
	char c;

	if (read(fd, &c, 1) < 0)
		return ERROR;
	return ready() ? OK : AGAIN;
}

/* Both follow a failure. */
static int load(const char *path)
{
	char c;
	int fd = open(path, O_RDONLY);

	if (fd < 0)
		return END;
	if (read(fd, &c, 1) < 0) {
		close(fd);
		return ERROR;
	}
	close(fd);
	return OK;
}

/* The value tested does not follow a failure, the one missed does. */
static int look(int fd)
{
	char c;

	if (!ready())
		return ERROR;
	if (read(fd, &c, 1) < 0)
		return END;
	return OK;
}

int misses_a_status(int fd)
{
	if (step(fd) == ERROR) // EXPECT: return-domain
		return -1;
	return 0;
}

int misses_a_failure(const char *path)
{
	if (load(path) == ERROR) // EXPECT: return-domain
		return -1;
	return 0;
}

int misses_the_only_failure(int fd)
{
	if (look(fd) == ERROR) // EXPECT: return-domain
		return -1;
	return 0;
}

int handles_both(int fd)
{
	int r = step(fd);

	if (r == ERROR)
		return -1;
	if (r == AGAIN)
		return 1;
	return 0;
}
