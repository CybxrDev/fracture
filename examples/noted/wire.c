#include "noted.h"

#include <arpa/inet.h>
#include <stdint.h>
#include <unistd.h>

/* The length the client announces. It is whatever the client says. */
size_t wire_read_length(int fd)
{
    uint32_t raw;
    if (read(fd, &raw, sizeof raw) != (ssize_t)sizeof raw)
        return 0;
    return ntohl(raw);
}

/* 0, or -1 if the note does not arrive or does not fit. */
int wire_read_note(int fd, struct note *n)
{
    size_t length = wire_read_length(fd);
    if (length == 0 || length > sizeof n->text)
        return -1;
    if (read(fd, n->digest, sizeof n->digest) != (ssize_t)sizeof n->digest)
        return -1;
    if (read(fd, n->text, length) != (ssize_t)length)
        return -1;
    n->length = length;
    return 0;
}
