struct ops { int (*verify)(const char *s); };
struct conn { const struct ops *ops; };
extern const struct ops plain_ops, strict_ops;
int conn_verify(struct conn *c, const char *s);
