// The loop leaves n = 1 even when argc is 0, so argv[n] may lie past the end.
#include <stdio.h>
#include <string.h>
int main(int argc, char *argv[]) {
    int n;
    char *path;
    for (n = 1; n < argc; n++) {
        if (strcmp(argv[n], "-v") != 0)
            break;
    }
    path = argv[n]; // EXPECT: trust-boundary
    if (path == NULL)
        return 1;
    puts(path);
    return 0;
}
