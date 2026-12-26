// argv[argc] is NULL and may be read. It matters if something needs a string.
#include <stdio.h>
#include <string.h>

static const char *shown(const char *s) { return s ? s : "nothing"; }

static size_t length(const char *s) { return strlen(s); }

int main(int argc, char **argv) {
    size_t n = 0;
    int i;
    if (argc < 1)
        return 1;
    for (i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-s") == 0) {
            i++;
            puts(shown(argv[i]));
        } else if (strcmp(argv[i], "-l") == 0) {
            i++;
            n += length(argv[i]); // EXPECT: trust-boundary
        } else if (strcmp(argv[i], "-2") == 0) {
            i += 2;
            puts(shown(argv[i])); // EXPECT: trust-boundary
        }
    }
    return n > 9;
}
