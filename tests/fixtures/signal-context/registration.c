// Every way of installing a handler, and signals that have none.
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef void (*handler_fn)(int);

static char *buffer;

static void on_int(int sig) { free(buffer); }
static void on_term(int sig, siginfo_t *info, void *context) { free(buffer); }
static void on_hup(int sig) { free(buffer); }
static void on_quit(int sig) { free(buffer); }
static void on_table(int sig) { free(buffer); }
static void on_struct(int sig) { free(buffer); }

// A wrapper around sigaction, as portable programs have.
static handler_fn install(int sig, handler_fn handler) {
    struct sigaction sa, old;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = handler;
    sigemptyset(&sa.sa_mask);
    if (sigaction(sig, &sa, &old) < 0)
        return SIG_ERR;
    return old.sa_handler;
}

static void install_twice_removed(int sig, handler_fn handler) {
    install(sig, handler);
}

static const struct {
    int sig;
    handler_fn handler;
} table[] = {{SIGUSR1, on_table}};

static struct sigaction prepared = {.sa_handler = on_struct};

int main(void) {
    struct sigaction sa;
    signal(SIGINT, on_int); // EXPECT: signal-context
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = on_term;
    sa.sa_flags = SA_SIGINFO;
    sigaction(SIGTERM, &sa, NULL); // EXPECT: signal-context
    install(SIGHUP, on_hup); // EXPECT: signal-context
    install_twice_removed(SIGQUIT, on_quit); // EXPECT: signal-context
    for (unsigned i = 0; i < sizeof table / sizeof table[0]; i++)
        signal(table[i].sig, table[i].handler); // EXPECT: signal-context
    sigaction(SIGUSR2, &prepared, NULL); // EXPECT: signal-context

    signal(SIGPIPE, SIG_IGN);
    install(SIGCHLD, SIG_DFL);
    for (;;) {
        buffer = malloc(10);
        free(buffer);
    }
}
