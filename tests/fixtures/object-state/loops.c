/* Arrays of descriptors, and handles that every round of a loop opens anew. */
#include <errno.h>
#include <stdlib.h>
#include <sys/socket.h>
#include <unistd.h>

int receive(int sock);
void note(const char *s);

/* a loop filled the array */
int gathered(int sock, int busy)
{
    int fds[3], i, j;
    for (i = 0; i < 3; i++) {
        if ((fds[i] = receive(sock)) == -1) {
            for (j = 0; j < i; j++)
                close(fds[j]);
            return -1;
        }
    }
    if (busy) {
        close(fds[0]);
        close(fds[1]);
        close(fds[2]);
        return 0;
    }
    return fds[0] + fds[1] + fds[2];
}

/* nothing did */
int not_gathered(int busy)
{
    int fds[3];
    if (busy) {
        close(fds[0]); // EXPECT: object-state
        return 0;
    }
    return 1;
}

/* a server that forks; the flag decides about the pair everywhere */
extern int use_pair, foreground, limit;
static int startup = -1;
static int *waiting;

int serve(int lsock, int *in, int *pair)
{
    int s, i, p[2];
    pid_t pid;
    for (;;) {
        for (i = 0; i < limit; i++) {
            if (waiting[i] != -1 && read(waiting[i], &s, 1) == 0) {
                close(waiting[i]);
                waiting[i] = -1;
            }
        }
        s = accept(lsock, NULL, NULL);
        if (s == -1)
            continue;
        if (pipe(p) == -1) {
            close(s);
            continue;
        }
        if (use_pair && socketpair(AF_UNIX, SOCK_STREAM, 0, pair) == -1) {
            close(s);
            close(p[0]);
            close(p[1]);
            continue;
        }
        for (i = 0; i < limit; i++)
            if (waiting[i] == -1) {
                waiting[i] = p[0];
                break;
            }
        if (foreground) {
            *in = s;
            close(p[0]);
            close(p[1]);
            if (use_pair)
                close(pair[0]);
            return 0;
        }
        if ((pid = fork()) == 0) {
            startup = p[1];
            *in = s;
            if (use_pair)
                close(pair[0]);
            return 0;
        }
        note("forked");
        close(p[1]);
        if (use_pair) {
            close(pair[1]);
            write(pair[0], "x", 1);
            close(pair[0]);
        }
        close(s);
    }
}

int start(int lsock)
{
    int in, pair[2];
    serve(lsock, &in, pair);
    if (use_pair) {
        dup2(pair[1], 5);
        close(pair[1]);
    }
    return in;
}

/* the pair is opened once, but closed in every round */
int serve_once(int lsock, int *pair)
{
    int s;
    if (use_pair && socketpair(AF_UNIX, SOCK_STREAM, 0, pair) == -1)
        return -1;
    for (;;) {
        s = accept(lsock, NULL, NULL);
        if (s == -1)
            continue;
        if (use_pair)
            close(pair[1]); // EXPECT: object-state
        close(s);
    }
}
