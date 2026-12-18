// argv[1] without looking at argc.
#include <stdio.h>
int main(int argc, char **argv) {
    puts(argv[1]); // EXPECT: trust-boundary
    if (argc == 3)
        puts(argv[2]);
    if (argc > 1)
        puts(argv[1]);
    if (argc > 1)
        puts(argv[2]); // EXPECT: trust-boundary
    return 0;
}
