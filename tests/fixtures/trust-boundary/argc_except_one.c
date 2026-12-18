// argc == 1 is excluded, 0 is not.
#include <stdio.h>
static void usage(void) { puts("usage"); }
int main(int argc, char *argv[]) {
    if (argc == 1) {
        usage();
        return 1;
    }
    puts(argv[1]); // EXPECT: trust-boundary
    return 0;
}
