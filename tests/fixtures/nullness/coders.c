/* Functions behind one pointer: some take no input and are given NULL. */
#include <stddef.h>

struct coder {
    int (*code)(struct coder *c, const size_t *in_pos, size_t *out_pos);
};

static int write_index(struct coder *c, const size_t *in_pos, size_t *out_pos)
{
    (void)c;
    (void)in_pos;
    return (int)++*out_pos;
}

static int copy_block(struct coder *c, const size_t *in_pos, size_t *out_pos)
{
    (void)c;
    *out_pos += *in_pos; // EXPECT: nullness
    return 0;
}

void use_index(struct coder *c) { c->code = write_index; }
void use_block(struct coder *c) { c->code = copy_block; }

int finish(struct coder *c, size_t *out_pos)
{
    return c->code(c, NULL, out_pos);
}

struct filter {
    int (*run)(struct filter *f, const size_t *in_pos);
};

static int count(struct filter *f, const size_t *in_pos)
{
    (void)f;
    return (int)*in_pos; // EXPECT: nullness
}

static int twice(struct filter *f, const size_t *in_pos)
{
    (void)f;
    return (int)(2 * *in_pos); // EXPECT: nullness
}

void use_count(struct filter *f) { f->run = count; }
void use_twice(struct filter *f) { f->run = twice; }

/* None of them can do without. */
int flush(struct filter *f)
{
    return f->run(f, NULL);
}
