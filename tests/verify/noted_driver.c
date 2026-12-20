/* Drives examples/noted from the outside, in place of its main.c. */
#include "noted.h"

#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* A pipe that delivers `count` notes of one byte, then `length`. */
static int client(int count, int length)
{
    static const char note[] = { 0, 0, 0, 1, 'x', 0, 0, 0, 'x' };
    char tail[4 + 512] = { 0, 0, (char)(length >> 8), (char)length };
    int fds[2], i;

    if (pipe(fds) != 0)
        exit(9);
    for (i = 0; i < count; i++)
        write(fds[1], note, sizeof note);
    if (length)
        write(fds[1], tail, 4 + (size_t)length);
    close(fds[1]);
    return fds[0];
}

/* The same mistake as in session_quota, in another place. */
static int other_quota(const char *name)
{
    return user_find(name)->quota;
}

/* The same kind of error as in session_store, in another place. */
static void other_double_free(void)
{
    char *volatile p = malloc(sizeof(struct note));
    free(p);
    free(p);
}

int main(int argc, char **argv)
{
    const char *what = argc > 1 ? argv[1] : "";
    struct conn *c;
    int i;

    if (!strcmp(what, "quota"))
        return session_quota("nobody");
    if (!strcmp(what, "other-quota"))
        return other_quota("nobody");
    if (!strcmp(what, "other-double-free"))
        other_double_free();
    if (!strcmp(what, "store")) {
        c = conn_open(client(17, 0), "test");
        for (i = 0; i < 17; i++)
            session_store(c);
    }
    if (!strcmp(what, "echo"))
        session_echo(conn_open(client(0, 400), "test"));
    if (!strcmp(what, "handler")) {
        signal(SIGALRM, session_expired);
        raise(SIGALRM);
    }
    /* The same calls, but not in a handler. */
    if (!strcmp(what, "no-handler"))
        session_expired(0);
    if (!strcmp(what, "print")) {
        for (i = 1; i < 3; i++) {
            dprintf(i, "==%d==ERROR: AddressSanitizer: SEGV on unknown address 0x000000000020 "
                       "(pc 0x1 bp 0x2 sp 0x3 T0)\n"
                       "    #0 0x000100000001 in session_quota session.c:20\n"
                       "SUMMARY: AddressSanitizer: SEGV session.c:20 in session_quota\n",
                    (int)getpid());
        }
        return 1;
    }
    if (!strcmp(what, "exit"))
        return 1;
    if (!strcmp(what, "wait"))
        sleep(60);
    /* Sandbox: a file outside .fracture/verify. */
    if (!strcmp(what, "write")) {
        FILE *f = fopen("escaped", "w");
        return f ? 0 : 7;
    }
    return 0;
}
