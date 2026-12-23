// A verdict, 1 or 0, or an error whose number is only known to be negative.
#include <stdlib.h>
#include <unistd.h>

extern int parse_version(const char *cert);
extern int listed(const char *cert, int depth);
extern void log_failure(const char *what);

static int is_authority(const char *cert, int depth) {
    int version = parse_version(cert);
    if (version < 0)
        return version;
    if (listed(cert, depth))
        return 1;
    return 0;
}

// An error counts as yes.
int accept(const char *cert, int depth) {
    if (is_authority(cert, depth) == 0) // EXPECT: return-domain
        return 0;
    return 1;
}

int accept_safely(const char *cert, int depth) {
    if (is_authority(cert, depth) <= 0)
        return 0;
    return 1;
}

// Errors of its own do not change what 0 means to it.
int verify(const char *cert, int depth) {
    int version = parse_version(cert);
    if (version < 0)
        return version;
    if (is_authority(cert, depth) == 0) { // EXPECT: return-domain
        log_failure(cert);
        return 0;
    }
    return 1;
}

int verify_safely(const char *cert, int depth) {
    int version = parse_version(cert), yes;
    if (version < 0)
        return version;
    yes = is_authority(cert, depth);
    if (yes < 0)
        return yes;
    if (yes == 0) {
        log_failure(cert);
        return 0;
    }
    return 1;
}

// 0 is the normal result here, 1 a remark, and the caller asks for trouble.
static int store(const char *cert, int depth) {
    int version = parse_version(cert);
    if (version < 0)
        return version;
    if (listed(cert, depth))
        return 1;
    return 0;
}

int has_trouble(const char *cert, int depth) {
    if (store(cert, depth) != 0)
        return 1;
    return 0;
}
