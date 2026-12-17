// The same unsafe call under conditions that make it more or less dangerous.
// tests/signal_context.rs checks the order.
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

static char *shared;
static volatile sig_atomic_t may_free;

static void exposed(int sig) { free(shared); }
static void ending(int sig) {
    free(shared);
    _exit(1);
}
static void crashed(int sig) { free(shared); }
static void flagged(int sig) {
    if (may_free)
        free(shared);
}
static void masked(int sig) { free(shared); }
static void brief(int sig) { free(shared); }
static void replaced(int sig) { free(shared); }
static void exits(int sig) { exit(1); }
static void formats(int sig) {
    char text[8];
    snprintf(text, sizeof text, "%d", sig);
}

static void work(void) {
    free(malloc(4));
    printf("working\n");
}

// Installed only while waiting.
static void wait_for_input(void) {
    char c;
    void (*old)(int) = signal(SIGINT, brief); // EXPECT: signal-context
    read(0, &c, 1);
    signal(SIGINT, old);
}

static void wait_with_timeout(void) {
    char c;
    signal(SIGQUIT, replaced); // EXPECT: signal-context
    read(0, &c, 1);
    signal(SIGQUIT, SIG_IGN);
}

int main(void) {
    sigset_t set, old;
    sigemptyset(&set);
    sigaddset(&set, SIGUSR2);
    sigprocmask(SIG_BLOCK, &set, &old);
    signal(SIGUSR2, masked); // EXPECT: signal-context

    signal(SIGTERM, exposed); // EXPECT: signal-context
    signal(SIGHUP, ending); // EXPECT: signal-context
    signal(SIGSEGV, crashed); // EXPECT: signal-context
    signal(SIGALRM, flagged); // EXPECT: signal-context
    signal(SIGUSR1, exits); // EXPECT: signal-context
    signal(SIGXCPU, formats); // EXPECT: signal-context
    for (;;) {
        work();
        may_free = 1;
        sigsuspend(&old);
        may_free = 0;
        wait_for_input();
        wait_with_timeout();
    }
}
