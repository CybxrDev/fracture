// Trusts what is in the structure.
#include "conn.h"
#include <stdio.h>
#include <string.h>

int body(struct conn *c) {
    memcpy(c->title, c->body_at, c->body); // EXPECT: trust-boundary
    return 0;
}

int safe(struct conn *c) {
    memcpy(c->title, c->body_at, c->safe_body);
    return 0;
}

int greet(struct conn *c) {
    printf((char *)c->body_at); // EXPECT: trust-boundary
    printf("%s", (char *)c->body_at);
    return 0;
}
