#include <stdio.h>
#include <string.h>
int main(int argc, char *argv[]) {
    int n;
    char *path;
    if (argc < 1)
        return 127;
    for (n = 1; n < argc; n++) {
        if (strcmp(argv[n], "-v") != 0)
            break;
    }
    path = argv[n];
    if (path == NULL)
        return 1;
    puts(path);
    return 0;
}
