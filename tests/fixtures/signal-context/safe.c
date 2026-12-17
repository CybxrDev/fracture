// Handlers that do nothing unsafe. Nothing here may be reported.
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static volatile sig_atomic_t stop;
static int wake[2];

static void on_term(int sig) { stop = sig; }

static void on_chld(int sig) {
    int saved = errno, status;
    while (waitpid(-1, &status, WNOHANG) > 0)
        ;
    signal(SIGCHLD, on_chld);
    errno = saved;
}

static void on_int(int sig) {
    const char text[] = "interrupted\n";
    write(2, text, strlen(text));
    _exit(1);
}

static void on_hup(int sig) {
    char c = 1;
    write(wake[1], &c, 1);
}

// Never reached: the call before does not return.
static void quit(void) { _exit(2); }
static void on_quit(int sig) {
    quit();
    printf("not printed\n");
}

// Unsafe, but only ordinary code calls it.
static void report(void) {
    char *s = malloc(20);
    printf("%d\n", stop);
    free(s);
}

int main(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_term;
    sigaction(SIGTERM, &sa, NULL);
    sa.sa_handler = SIG_IGN;
    sigaction(SIGPIPE, &sa, NULL);
    signal(SIGCHLD, on_chld);
    signal(SIGINT, on_int);
    signal(SIGHUP, on_hup);
    signal(SIGQUIT, on_quit);
    signal(SIGTSTP, SIG_DFL);
    while (!stop)
        report();
    exit(0);
}
