// One problem, however often the value is used with the same buffer.
#include <stdint.h>
#include <sys/socket.h>

struct hello { uint32_t kind; };

int repeated(int fd) {
    static int names[8];
    struct hello h;
    if (recv(fd, &h, sizeof h, 0) != sizeof h)
        return -1;
    if (names[h.kind] == 1) // EXPECT: trust-boundary
        return 1;
    return names[h.kind] + names[h.kind + 1];
}
