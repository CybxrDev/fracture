#include "noted.h"

#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

static void *reporter(void *arg)
{
    (void)arg;
    for (;;) {
        sleep(60);
        /* MISMATCH shared-state: stats.c changes this under stats.lock. */
        if (stats.stored > 1000)
            stats.stored = 0;
    }
    return NULL;
}

int main(int argc, char **argv)
{
    pthread_t thread;
    struct conn *c;
    struct user *u;
    int failed;

    if (argc < 2)
        return 2;
    signal(SIGALRM, session_expired);
    if (pthread_create(&thread, NULL, reporter, NULL) != 0)
        return 1;

    /* The same call as in session_quota, checked. */
    u = user_find(argv[1]);
    if (!u) {
        log_line("no such user", argv[1]);
        return 1;
    }
    c = conn_open(STDIN_FILENO, u->name);
    if (!c)
        return 1;
    alarm(30);
    printf("quota %d\n", session_quota(argv[1]));
    failed = session_store(c) != 0 || session_echo(c) != 0;
    if (failed)
        stats_dropped(0);
    failed |= session_goodbye(c) != 0;
    printf("stored %lu\n", stats_reset());
    free(c->peer);
    free(c);
    return failed;
}
