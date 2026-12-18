#include <stddef.h>
struct conn {
    int fd;
    unsigned char *rbuf;
    size_t rcap;
    size_t rlen;
    size_t body;
    size_t safe_body;
    unsigned char *body_at;
    char title[32];
};
int fill(struct conn *c);
int header(struct conn *c);
int body(struct conn *c);
int safe(struct conn *c);
