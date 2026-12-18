// Ways of making sure that an argument exists.
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
static void usage(const char *name) {
    fprintf(stderr, "usage: %s FILE\n", name);
    exit(2);
}
static int two(char **argv) { return argv[0][0]; }
int main(int argc, char *argv[]) {
    int i, c;
    if (argc != 3 && argc != 4)
        usage(argv[0]);
    puts(argv[1]);
    puts(argv[2]);
    for (i = 1; i < argc; i++) {
        puts(argv[i]);
        if (i + 1 < argc)
            puts(argv[i + 1]);
        if (++i >= argc)
            usage(argv[0]);
        puts(argv[i]);
    }
    switch (argc) {
    case 4:
        puts(argv[3]);
        break;
    default:
        break;
    }
    while ((c = getopt(argc, argv, "v")) != -1)
        ;
    if (optind < argc)
        puts(argv[optind]);
    if (argc - optind < 2)
        usage(argv[0]);
    puts(argv[optind + 1]);
    argc -= optind;
    argv += optind;
    if (argc < 1)
        usage("x");
    puts(argv[0]);
    while (argc > 0) {
        puts(argv[0]);
        argc--;
        argv++;
    }
    return two(argv - 1);
}
