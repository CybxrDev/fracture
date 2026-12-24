// Options that take a value: `i == argc` after `i++` means there is none.
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
    int i;
    if (argc < 1)
        return 1;
    for (i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-n") == 0) {
            i++;
            if (i == argc)
                return 2;
            puts(argv[i]);
        } else if (strcmp(argv[i], "-p") == 0) {
            i += 2;
            if (i == argc)
                return 2;
            puts(argv[i]); // EXPECT: trust-boundary
        }
    }
    return 0;
}
