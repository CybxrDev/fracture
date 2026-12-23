// Handlers that jump out of the code they interrupt.
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

static jmp_buf reading, waiting, late;

static void stop_reading(int sig) {
    longjmp(reading, 1); // EXPECT: signal-context
}

// Allocates while the alarm may go off.
char *read_all(int fd) {
    char *buf = NULL;
    size_t n = 0;
    if (setjmp(reading) != 0)
        return NULL;
    signal(SIGALRM, stop_reading);
    alarm(30);
    for (;;) {
        buf = realloc(buf, n + 1);
        if (buf == NULL || read(fd, buf + n, 1) != 1)
            break;
        n++;
    }
    alarm(0);
    return buf;
}

static void stop_waiting(int sig) { longjmp(waiting, 1); }

// Only waits. What it does afterwards cannot be interrupted any more.
char *read_line(int fd) {
    char line[80], *copy;
    ssize_t n;
    if (setjmp(waiting) != 0)
        return NULL;
    signal(SIGUSR1, stop_waiting);
    n = read(fd, line, sizeof line);
    signal(SIGUSR1, SIG_IGN);
    copy = malloc(80);
    if (copy != NULL && n > 0)
        copy[0] = line[0];
    return copy;
}

// The same through an alarm that is taken back.
static void stop_late(int sig) { longjmp(late, 1); }

int wait_for(int fd) {
    char c;
    if (setjmp(late) != 0)
        return -1;
    signal(SIGALRM, stop_late);
    alarm(5);
    if (read(fd, &c, 1) != 1)
        c = 0;
    alarm(0);
    printf("%c\n", c);
    return 0;
}
