// Untrusted strings copied without a limit or used as a format.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <syslog.h>

int unlimited(void) {
    char path[64];
    char *home = getenv("HOME");
    if (!home)
        return -1;
    strcpy(path, home); // EXPECT: trust-boundary
    return path[0];
}

int measured(void) {
    char path[64];
    char *home = getenv("HOME");
    if (!home || strlen(home) >= sizeof path)
        return -1;
    strcpy(path, home);
    return path[0];
}

char *duplicated(void) {
    char *home = getenv("HOME");
    char *copy;
    if (!home)
        return NULL;
    copy = malloc(strlen(home) + 1);
    if (!copy)
        return NULL;
    strcpy(copy, home);
    return copy;
}

int from_a_short_line(FILE *f) {
    char line[64], copy[64];
    if (!fgets(line, sizeof line, f))
        return -1;
    strcpy(copy, line);
    return copy[0];
}

static void note(const char *text) {
    syslog(LOG_INFO, text); // EXPECT: trust-boundary
}

static void note_ok(const char *text) { syslog(LOG_INFO, "%s", text); }

void notes(FILE *f) {
    char line[64];
    if (!fgets(line, sizeof line, f))
        return;
    note(line);
    note_ok(line);
    note_ok("hello");
}

int measured_copy(void) {
    char path[64];
    char *home = getenv("HOME");
    size_t n;
    if (!home)
        return -1;
    n = strlen(home);
    memcpy(path, home, n + 1); // EXPECT: trust-boundary
    return path[0];
}

int number(void) {
    static int table[10];
    char *s = getenv("N");
    int n = s ? atoi(s) : 0;
    return table[n]; // EXPECT: trust-boundary
}

int number_checked(void) {
    static int table[10];
    char *s = getenv("N");
    int n = s ? atoi(s) : 0;
    if (n < 0 || n >= 10)
        return 0;
    return table[n];
}
