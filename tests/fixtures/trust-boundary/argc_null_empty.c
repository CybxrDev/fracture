// With an empty argument list, argv[1] is beyond the NULL.
#include <stdio.h>

static const char *shown(const char *s) { return s ? s : "nothing"; }

int main(int argc, char **argv) {
    puts(shown(argv[1])); // EXPECT: trust-boundary
    return argc;
}
