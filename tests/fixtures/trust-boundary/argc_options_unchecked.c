// Both are moved, but nobody looks at how many arguments are left.
#include <stdio.h>
#include <unistd.h>
int main(int argc, char *argv[]) {
    while (getopt(argc, argv, "v") != -1)
        ;
    argc -= optind;
    argv += optind;
    puts(argv[1]); // EXPECT: trust-boundary
    return argc;
}
