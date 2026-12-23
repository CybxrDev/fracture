/* Rights kept because giving them up failed and nobody looked. */
#include <fcntl.h>
#include <grp.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

void runs_a_program(uid_t uid, char **argv)
{
	setuid(uid); // EXPECT: return-domain
	execv(argv[0], argv);
	_exit(127);
}

void runs_a_program_if_dropped(uid_t uid, char **argv)
{
	if (setuid(uid) != 0)
		_exit(1);
	execv(argv[0], argv);
	_exit(127);
}

/* The first call only matters if the second fails too. */
void drops_twice(uid_t uid, char **argv)
{
	seteuid(uid);
	setuid(uid); // EXPECT: return-domain
	execv(argv[0], argv);
	_exit(127);
}

void second_is_checked(uid_t uid, char **argv)
{
	seteuid(uid);
	if (setuid(uid) != 0)
		_exit(1);
	execv(argv[0], argv);
	_exit(127);
}

int opens_as_user(uid_t uid, const char *path)
{
	seteuid(uid); // EXPECT: return-domain
	return open(path, O_RDONLY);
}

/* Asks afterwards. */
int asks_afterwards(uid_t uid, const char *path)
{
	seteuid(uid);
	if (geteuid() != uid)
		return -1;
	return open(path, O_RDONLY);
}

/* Asks, but does nothing with the answer. */
int asks_in_vain(uid_t uid, const char *path)
{
	seteuid(uid); // EXPECT: return-domain
	geteuid();
	return open(path, O_RDONLY);
}

/* Takes rights back: a failure leaves fewer. */
int takes_back(uid_t uid, const char *path)
{
	int fd = -1;

	if (seteuid(uid) == 0)
		fd = open(path, O_RDONLY);
	seteuid(0);
	if (fd == -1)
		fd = open("/etc/default", O_RDONLY);
	return fd;
}

static uid_t before;

int takes_back_what_it_had(uid_t uid, const char *path)
{
	before = geteuid();
	if (seteuid(uid) != 0)
		return -1;
	close(open(path, O_RDONLY));
	seteuid(before);
	return open("/etc/default", O_RDONLY);
}

/* Given back before anything is done. */
int nothing_in_between(uid_t uid)
{
	seteuid(uid);
	puts("nobody");
	seteuid(0);
	return open("/etc/default", O_RDONLY);
}

void ends(uid_t uid, int status)
{
	setuid(uid);
	exit(status);
}

/* Any process may go on as its real group, but only its real user if that
   user does not have too many processes. */
void own_group(char **argv)
{
	setgid(getgid());
	execv(argv[0], argv);
	_exit(127);
}

void own_user(char **argv)
{
	setuid(getuid()); // EXPECT: return-domain
	execv(argv[0], argv);
	_exit(127);
}

void group_of_another(gid_t gid, char **argv)
{
	setgid(gid); // EXPECT: return-domain
	execv(argv[0], argv);
	_exit(127);
}

void old_groups(const char *user, gid_t gid, char **argv)
{
	initgroups(user, gid); // EXPECT: return-domain
	execv(argv[0], argv);
	_exit(127);
}

int leaves_the_rest_in_reach(const char *dir, const char *path)
{
	chroot(dir); // EXPECT: return-domain
	return open(path, O_RDONLY);
}

int is_confined(const char *dir, const char *path)
{
	if (chroot(dir) != 0)
		return -1;
	return open(path, O_RDONLY);
}

/* The caller goes on. */
static void become(uid_t uid)
{
	setuid(uid); // EXPECT: return-domain
}

static void show(const char *path)
{
	FILE *f = fopen(path, "r");

	if (f) {
		putchar(getc(f));
		fclose(f);
	}
}

void session(uid_t uid, const char *path)
{
	become(uid);
	show(path);
}

/* Nothing is seen that rights matter for. */
void only_prints(uid_t uid)
{
	setuid(uid);
	puts("hello");
}
