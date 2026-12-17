// Blocking that protects the unsafe work, and blocking that ends too early.
#include <signal.h>
#include <stdlib.h>
#include <unistd.h>

static char *shared;
static void on_usr1(int sig) { free(shared); }
static void on_usr2(int sig) { free(shared); }

static void block(sigset_t *old) {
    sigset_t set;
    sigfillset(&set);
    sigprocmask(SIG_BLOCK, &set, old);
}

// A set filled once and used by a pair of helpers, which does protect.
static sigset_t critical;
static void on_hup(int sig) {
    signal(SIGHUP, on_hup);
    free(shared);
}
static void enter(void) { sigprocmask(SIG_BLOCK, &critical, NULL); }
static void leave(void) { sigprocmask(SIG_UNBLOCK, &critical, NULL); }
static void prepare(void) {
    sigemptyset(&critical);
    sigaddset(&critical, SIGHUP);
    signal(SIGHUP, on_hup); // EXPECT: signal-context
}

int main(int argc, char **argv) {
    sigset_t old, one;
    signal(SIGUSR1, argc > 1 ? on_usr1 : SIG_IGN); // EXPECT: signal-context
    signal(SIGUSR2, on_usr2); // EXPECT: signal-context
    block(&old);
    getpid();
    sigprocmask(SIG_SETMASK, &old, NULL);
    sigemptyset(&one);
    sigaddset(&one, SIGUSR2);
    sigprocmask(SIG_BLOCK, &one, NULL);
    shared = malloc(3);
    sigprocmask(SIG_UNBLOCK, &one, NULL);
    pause();
    signal(SIGUSR2, SIG_IGN);
    prepare();
    enter();
    free(shared);
    leave();
    return 0;
}
