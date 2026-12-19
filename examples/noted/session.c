#include "noted.h"

#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* Runs when a client is silent for too long; main.c installs it for SIGALRM. */
void session_expired(int sig)
{
    (void)sig;
    /* MISMATCH signal-context: log_line allocates, and the signal may have
     * interrupted an allocation. */
    log_line("expired", "client");
    _exit(1);
}

int session_quota(const char *name)
{
    /* MISMATCH nullness: user_find returns NULL for a name it does not know. */
    return user_find(name)->quota;
}

int session_store(struct conn *c)
{
    struct note *n = malloc(sizeof *n);
    size_t length;

    if (!n)
        return -1;
    if (wire_read_note(c->fd, n) != 0) {
        free(n);
        return -1;
    }
    /* MISMATCH return-domain: -1 means "cannot be checked", and is not 0. */
    if (!digest_check(n)) {
        free(n);
        return -1;
    }
    length = n->length;
    if (queue_push(n) != 0) {
        /* MISMATCH lifetime: queue_push has freed the note already. */
        free(n);
        return -1;
    }
    stats_stored(length);
    return 0;
}

int session_echo(struct conn *c)
{
    char text[NOTE_MAX];
    size_t length = wire_read_length(c->fd);

    /* MISMATCH trust-boundary: the length is the client's word. wire_read_note
     * checks it, this does not. */
    if (read(c->fd, text, length) != (ssize_t)length)
        return -1;
    return write(c->fd, text, length) == (ssize_t)length ? 0 : -1;
}

int session_goodbye(struct conn *c)
{
    conn_hang_up(c);
    /* MISMATCH object-state: conn_hang_up has closed the descriptor. */
    return conn_send(c, "bye\n");
}
