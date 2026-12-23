// Timeouts from a queue: one handler runs whatever is due.
#include <setjmp.h>
#include <signal.h>
#include <stdlib.h>
#include <unistd.h>

struct event {
    void (*run)(int);
    int arg;
};
static struct event slots[4], *volatile due;

static void tick(int sig) {
    if (due != NULL)
        due->run(due->arg);
}

static struct event *set_event(int seconds, void (*run)(int), int arg) {
    struct event *e = &slots[arg & 3];
    e->run = run;
    e->arg = arg;
    due = e;
    signal(SIGALRM, tick);
    alarm(seconds);
    return e;
}

static void clear_event(struct event *e) {
    if (due == e)
        due = NULL;
}

static jmp_buf collecting, polling;
static void too_slow(int arg) {
    longjmp(collecting, 1); // EXPECT: signal-context
}
static void poll_over(int arg) { longjmp(polling, 1); }

static char *grow(char *p, size_t n) { return realloc(p, n); }

char *collect(int fd) {
    static struct event *timeout;
    char *volatile text = malloc(1);
    size_t n = 0;
    if (setjmp(collecting) != 0)
        return NULL;
    timeout = set_event(10, too_slow, 1);
    while (text != NULL && read(fd, text + n, 1) == 1)
        text = grow(text, ++n + 1);
    clear_event(timeout);
    return text;
}

char *poll_once(int fd) {
    static struct event *timeout;
    char *volatile text = malloc(1);
    if (setjmp(polling) != 0)
        return NULL;
    timeout = set_event(10, poll_over, 2);
    if (text != NULL && read(fd, text, 1) != 1)
        text[0] = 0;
    clear_event(timeout);
    return grow(text, 2);
}

static jmp_buf closing;
static void close_over(int arg) { longjmp(closing, 1); }

// The timer is optional. Where there is none, nothing can jump.
int close_slowly(int fd, char *text, int seconds) {
    struct event *timeout = NULL;
    int r;
    if (seconds > 0) {
        if (setjmp(closing) != 0)
            return -1;
        timeout = set_event(seconds, close_over, 3);
    }
    r = close(fd);
    if (timeout != NULL)
        clear_event(timeout);
    free(text);
    return r;
}
