#include "log.h"
#include <stdio.h>

void log_message(const char *text) { fprintf(stderr, "%s\n", text); }

void on_signal(int sig, void (*handler)(int)) { signal(sig, handler); }
