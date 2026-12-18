#include <stddef.h>
struct key { int bits; char *data; };
struct session { struct key *key; int state; };
int key_import(struct session *s, const char *text);
void session_destroy(struct session *s);
