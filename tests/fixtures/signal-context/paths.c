// Unsafe calls behind several functions and function pointers.
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <syslog.h>
#include <unistd.h>

struct sink {
    void (*emit)(const char *text);
};

static void emit_syslog(const char *text) { syslog(LOG_INFO, "%s", text); }
static struct sink sink = {emit_syslog};

static void write_entry(const char *text) { sink.emit(text); }
static void log_event(const char *text) { write_entry(text); }
static void on_alarm(int sig) { log_event("timeout"); }

static void release(void *p) { free(p); }
static void with(void *p, void (*action)(void *)) { action(p); }
static void on_usr1(int sig) { with(NULL, release); }

// Two ways to the same danger are one finding.
static void on_usr2(int sig) {
    if (sig)
        log_event("a");
    else
        write_entry("b");
    free(NULL);
}

// Two dangers are two findings (see the ranking test).
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static void on_term(int sig) {
    pthread_mutex_lock(&lock);
    puts("bye");
    _exit(1);
}

// Recursion must end.
static void recurse(int n) {
    if (n)
        recurse(n - 1);
    write(1, "x", 1);
}
static void on_hup(int sig) { recurse(3); }

int main(void) {
    signal(SIGALRM, on_alarm); // EXPECT: signal-context
    signal(SIGUSR1, on_usr1); // EXPECT: signal-context
    signal(SIGUSR2, on_usr2); // EXPECT: signal-context
    signal(SIGTERM, on_term); // EXPECT: signal-context
    signal(SIGHUP, on_hup);
    for (;;) {
        pthread_mutex_lock(&lock);
        free(malloc(3));
        printf("working\n");
        pthread_mutex_unlock(&lock);
    }
}
