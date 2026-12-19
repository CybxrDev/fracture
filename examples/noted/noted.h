/* noted: a tiny daemon that stores short notes. Each file is reasonable on its
 * own. The mistakes are in what one file assumes about another. */
#ifndef NOTED_H
#define NOTED_H

#include <pthread.h>
#include <stddef.h>

#define NOTE_MAX 256

struct user {
    char name[32];
    int quota;
};

struct note {
    unsigned char digest[4];
    size_t length;
    char text[NOTE_MAX];
};

struct conn {
    int fd;
    char *peer;
};

struct stats {
    pthread_mutex_t lock;
    unsigned long stored;
    unsigned long bytes;
};

/* users.c */
struct user *user_find(const char *name);

/* digest.c */
int digest_check(const struct note *n);

/* wire.c */
int wire_read_note(int fd, struct note *n);
size_t wire_read_length(int fd);

/* queue.c */
int queue_push(struct note *n);

/* conn.c */
struct conn *conn_open(int fd, const char *peer);
int conn_send(struct conn *c, const char *text);
void conn_hang_up(struct conn *c);

/* stats.c */
extern struct stats stats;
void stats_stored(size_t bytes);
void stats_dropped(size_t bytes);
unsigned long stats_reset(void);

/* log.c */
void log_line(const char *what, const char *who);

/* session.c */
void session_expired(int sig);
int session_quota(const char *name);
int session_store(struct conn *c);
int session_echo(struct conn *c);
int session_goodbye(struct conn *c);

#endif
