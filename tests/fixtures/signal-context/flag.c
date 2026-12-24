/* A handler that says it is one, so that what it calls does less. */
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

volatile sig_atomic_t handling;
volatile sig_atomic_t other;
int at_once;

static void report(const char *text)
{
	if (handling) {
		write(2, text, strlen(text));
		return;
	}
	fputs(text, stderr);
}

static void report_wrongly(const char *text)
{
	if (!handling) {
		write(2, text, strlen(text));
		return;
	}
	fputs(text, stderr);
}

static void report_later(const char *text)
{
	if (handling && !at_once) {
		write(2, text, strlen(text));
		return;
	}
	fputs(text, stderr);
}

static void says_so(int sig)
{
	handling = 1;
	report("signal\n");
	handling = 0;
}

static void says_so_too_late(int sig)
{
	report("signal\n");
	handling = 1;
	report("signal\n");
	handling = 0;
}

static void says_so_no_longer(int sig)
{
	handling = 1;
	handling = 0;
	report("signal\n");
}

static void says_something_else(int sig)
{
	other = 1;
	report("signal\n");
	other = 0;
}

static void is_misunderstood(int sig)
{
	handling = 1;
	report_wrongly("signal\n");
	handling = 0;
}

static void puts_it_off(int sig)
{
	handling = 1;
	report_later("signal\n");
	handling = 0;
}

int happened;

static void says_what_happened(int sig)
{
	handling = 1;
	report("signal\n");
	happened = 1;
	handling = 0;
	write(2, "done\n", 5);
}

int main(void)
{
	signal(SIGHUP, says_so);
	signal(SIGALRM, says_what_happened);
	signal(SIGINT, says_so_too_late);    // EXPECT: signal-context
	signal(SIGQUIT, says_so_no_longer);  // EXPECT: signal-context
	signal(SIGTERM, says_something_else); // EXPECT: signal-context
	signal(SIGUSR1, is_misunderstood);   // EXPECT: signal-context
	signal(SIGUSR2, puts_it_off);        // EXPECT: signal-context
	for (;;)
		report("working\n");
}
