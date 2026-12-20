#include "all.h"
#include <sys/socket.h>
struct hello { uint32_t kind; };
int start(int fd, struct a *a) {
    struct hello h;
    if (recv(fd, &h, sizeof h, 0) != sizeof h)
        return -1;
    a->x = h.kind;
    return 0;
}
