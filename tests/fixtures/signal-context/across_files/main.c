#include "log.h"
#include <unistd.h>

static volatile sig_atomic_t seen;
static void loud(int sig) { log_message("signal"); }
static void quiet(int sig) { seen = 1; }

int main(void) {
    on_signal(SIGTERM, loud); // EXPECT: signal-context
    on_signal(SIGINT, quiet);
    while (!seen)
        log_message("working");
    return 0;
}
