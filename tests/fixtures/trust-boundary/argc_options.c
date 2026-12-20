// `argv` was advanced past the options, `argc` was not: what `argc` says about
// `argv` is then not visible here.
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
int main(int argc, char *argv[]) {
    while (getopt(argc, argv, "v") != -1)
        ;
    if (optind == argc || argc > optind + 2)
        exit(2);
    argv += optind;
    puts(argv[0]);
    char *second = *(argv + 1);
    return second ? 0 : 1;
}
