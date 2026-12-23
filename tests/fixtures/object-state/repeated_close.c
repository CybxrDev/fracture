/* Closing again because closing failed, and closing twice in any case. */
#include <errno.h>
#include <unistd.h>

static int again(int r)
{
    return r == -1 && errno == EINTR;
}

void close_stubbornly(int from)
{
    int fd = dup(from);
    if (fd == -1)
        return;
    while (again(close(fd))) // EXPECT: object-state
        ;
}

void close_twice(int from)
{
    int fd = dup(from);
    if (fd == -1)
        return;
    if (close(fd) == -1)
        return;
    close(fd); // EXPECT: object-state
}
