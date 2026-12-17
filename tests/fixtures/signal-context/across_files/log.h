#include <signal.h>
void log_message(const char *text);
void on_signal(int sig, void (*handler)(int));
