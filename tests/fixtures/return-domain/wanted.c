/* Lengths that were only wanted: the text may have been cut. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <syslog.h>
#include <unistd.h>

void sends_too_much(int fd, const char *name)
{
	char buf[64];
	int n = snprintf(buf, sizeof(buf), "hello %s\n", name);

	write(fd, buf, n); // EXPECT: return-domain
}

void compares(int fd, const char *name)
{
	char buf[64];
	int n = snprintf(buf, sizeof(buf), "hello %s\n", name);

	if (n < 0 || (size_t)n >= sizeof(buf))
		return;
	write(fd, buf, n);
}

void clamps(int fd, const char *name)
{
	char buf[64];
	int n = snprintf(buf, sizeof(buf), "hello %s\n", name);

	if (n > (int)sizeof(buf) - 1)
		n = sizeof(buf) - 1;
	write(fd, buf, n);
}

void clamps_in_the_call(int fd, const char *name)
{
	char buf[64];
	int n = snprintf(buf, sizeof(buf), "hello %s\n", name);

	write(fd, buf, n < (int)sizeof(buf) ? n : (int)sizeof(buf) - 1);
}

/* An error is not all that can happen. */
void looks_for_errors_only(int fd, const char *name)
{
	char buf[64];
	int n = snprintf(buf, sizeof(buf), "hello %s\n", name);

	if (n < 0)
		return;
	write(fd, buf, n); // EXPECT: return-domain
}

/* Says so, and goes on. */
void only_complains(int fd, const char *name)
{
	char buf[64];
	int n = snprintf(buf, sizeof(buf), "hello %s\n", name);

	if (n >= (int)sizeof(buf))
		puts("cut");
	write(fd, buf, n); // EXPECT: return-domain
}

/* A test of the progress is none of the size. */
void in_pieces(int fd, const char *name)
{
	char buf[64];
	int sent = 0, n = snprintf(buf, sizeof(buf), "hello %s\n", name);

	while (sent < n) {
		int r = write(fd, buf + sent, n - sent); // EXPECT: return-domain

		if (r <= 0)
			return;
		sent += r;
	}
}

/* At most 6 + 11 + 1 characters. */
void always_fits(int fd, int n)
{
	char buf[32];
	int len = snprintf(buf, sizeof(buf), "hello %d\n", n);

	write(fd, buf, len);
}

void barely_does_not_fit(int fd, int n)
{
	char buf[12];
	int len = snprintf(buf, sizeof(buf), "hello %d\n", n);

	write(fd, buf, len); // EXPECT: return-domain
}

static void greet(int fd, const char *word)
{
	char buf[32];
	int len = snprintf(buf, sizeof(buf), "%s %.8s\n", word, getenv("USER"));

	write(fd, buf, len);
}

void greetings(int fd)
{
	greet(fd, "hello");
	greet(fd, "good morning");
}

char *measures_first(const char *name)
{
	int n = snprintf(NULL, 0, "hello %s", name);
	char *p = malloc(n + 1);

	if (!p)
		return NULL;
	n = snprintf(p, n + 1, "hello %s", name);
	p[n] = '\0';
	return p;
}

int computes_the_size(int fd, const char *name)
{
	size_t size = strlen(name) + 10;
	char *p = malloc(size);
	int n;

	if (!p)
		return -1;
	n = snprintf(p, size, "hello %s", name);
	return write(fd, p, n);
}

void only_logs(const char *name)
{
	char buf[64];
	int n = snprintf(buf, sizeof(buf), "hello %s\n", name);

	syslog(LOG_INFO, "%d: %s", n, buf);
}

void ends_the_string(const char *name, char *out)
{
	char buf[64];
	int n = snprintf(buf, sizeof(buf), "hello %s\n", name);

	buf[n - 1] = '\0'; // EXPECT: return-domain
	strcpy(out, buf);
}

/* Another buffer, as large as it takes. */
void indexes_another(const char *name, char *mark)
{
	char buf[64];
	int n = snprintf(buf, sizeof(buf), "hello %s\n", name);

	mark[n] = 1;
	puts(buf);
}

/* What is left of the size wraps around. */
void adds_up(char *out, size_t size, const char *a, const char *b)
{
	size_t n = 0;

	n += snprintf(out + n, size - n, "a=%s", a);
	n += snprintf(out + n, size - n, "b=%s", b); // EXPECT: return-domain
}

void adds_up_with_care(char *out, size_t size, const char *a, const char *b)
{
	size_t n = 0;

	n += snprintf(out + n, size - n, "a=%s", a);
	if (n >= size)
		return;
	n += snprintf(out + n, size - n, "b=%s", b);
}

void moves_along(char *out, char *end, const char **words)
{
	for (; *words; words++)
		out += snprintf(out, end - out, "%s ", *words); // EXPECT: return-domain
}

void moves_along_with_care(char *out, char *end, const char **words)
{
	for (; *words; words++) {
		int n = snprintf(out, end - out, "%s ", *words);

		if (n >= end - out)
			return;
		out += n;
	}
}

void copies(int fd, const char *name)
{
	char buf[64];

	write(fd, buf, strlcpy(buf, name, sizeof(buf))); // EXPECT: return-domain
}

/* Passed on: the callee trusts the length, or does not. */
static void put(int fd, const char *text, int len)
{
	write(fd, text, len);
}

static void put_some(int fd, const char *text, int len)
{
	if (len > 63)
		len = 63;
	write(fd, text, len);
}

void through_a_function(int fd, const char *name)
{
	char buf[64];
	int n = snprintf(buf, sizeof(buf), "hello %s\n", name);

	put_some(fd, buf, n);
	put(fd, buf, n); // EXPECT: return-domain
}

/* A wrapper returns the same kind of length. */
static int format(char *buf, size_t size, const char *fmt, ...)
{
	va_list ap;
	int n;

	va_start(ap, fmt);
	n = vsnprintf(buf, size, fmt, ap);
	va_end(ap);
	return n;
}

static int format_safely(char *buf, size_t size, const char *fmt, ...)
{
	va_list ap;
	int n;

	va_start(ap, fmt);
	n = vsnprintf(buf, size, fmt, ap);
	va_end(ap);
	if (n >= (int)size)
		n = size - 1;
	return n;
}

void uses_a_wrapper(int fd, const char *name)
{
	char buf[64];
	int n = format(buf, sizeof(buf), "%s\n", name);

	write(fd, buf, n); // EXPECT: return-domain
}

void uses_a_safe_wrapper(int fd, const char *name)
{
	char buf[64];
	int n = format_safely(buf, sizeof(buf), "%s\n", name);

	write(fd, buf, n);
}

/* Kept in an object until it is sent. */
struct message {
	char *text;
	int size, length, sent;
};

void prepare(struct message *m, const char *name)
{
	m->sent = 0;
	m->length = snprintf(m->text, m->size, "hello %s\n", name);
}

void deliver(struct message *m, int fd)
{
	int n = write(fd, m->text + m->sent, m->length - m->sent); // EXPECT: return-domain

	if (n > 0)
		m->sent += n;
}

struct note {
	char *text;
	int size, length;
};

void write_down(struct note *m, const char *name)
{
	m->length = snprintf(m->text, m->size, "hello %s\n", name);
	if (m->length >= m->size)
		m->length = m->size - 1;
}

void hand_in(struct note *m, int fd)
{
	write(fd, m->text, m->length);
}

/* The buffer is replaced by one that is large enough. */
char *grows(const char *name)
{
	size_t size = 16;
	char *p = malloc(size);
	int n;

	if (!p)
		return NULL;
	n = snprintf(p, size, "hello %s", name);
	if (n < 0)
		return p;
	if ((size_t)n + 1 > size) {
		free(p);
		p = malloc(n + 1);
		if (!p)
			return NULL;
		strcpy(p, "hello ");
		strcat(p, name);
	}
	p[n] = '\0';
	return p;
}

/* Less certain: only constants have an unknown length. */
static const struct {
	const char *word;
	int code;
} words[] = { { "yes", 1 }, { "no", 0 } };

void answers(int fd, int i)
{
	char buf[64];
	int n = snprintf(buf, sizeof(buf), "answer: %s\n", words[i & 1].word);

	write(fd, buf, n); // EXPECT: return-domain
}

/* Less certain: the caller can know that 40 characters are enough. */
void numbers(int fd, char *buf, size_t size, int a, int b)
{
	int n = snprintf(buf, size, "%d %d\n", a, b);

	write(fd, buf, n); // EXPECT: return-domain
}

/* The room runs out only if both are long. */
void two_short_ones(int fd, int a, int b)
{
	char buf[64];
	int n = 0;

	n += snprintf(buf + n, sizeof(buf) - n, "a=%d ", a);
	n += snprintf(buf + n, sizeof(buf) - n, "b=%d\n", b);
	write(fd, buf, n);
}

/* Less certain: short pieces, but nothing says how many. */
void list(int fd, const unsigned char *codes, int count)
{
	char buf[1024], *p = buf;
	int i;

	for (i = 0; i < count; i++)
		p += snprintf(p, sizeof(buf) - (p - buf), "%d,", codes[i]); // EXPECT: return-domain
	puts(buf);
}

/* A number, whichever way it is chosen. */
void chosen_number(int fd, int ok, unsigned long n)
{
	static const char format[] = "n=%lu\n";
	char buf[32];
	int len = snprintf(buf, sizeof(buf), format, ok ? n : 0);

	write(fd, buf, len);
}

static const char *const names[] = { "zero", "one", "two" };

/* Less certain, like `answers`. */
void name(int fd, unsigned i)
{
	char buf[32];
	int n = snprintf(buf, sizeof(buf), "%s\n", names[i % 3]);

	write(fd, buf, n); // EXPECT: return-domain
}

/* A second try, with as much room as the first one asked for. */
struct text {
	char *start, *end;
	size_t size;
};

static void make_room(struct text *t, size_t size)
{
	size_t used = t->end - t->start;
	char *p = realloc(t->start, size);

	if (!p)
		abort();
	t->start = p;
	t->end = p + used;
	t->size = size;
}

int append(struct text *t, const char *fmt, va_list ap)
{
	int left = t->size - (t->end - t->start), n;
	va_list again;

	va_copy(again, ap);
	n = vsnprintf(t->end, left, fmt, ap);
	if (n >= left) {
		left = ++n - left;
		make_room(t, t->size + left);
		n = vsnprintf(t->end, n, fmt, again);
	}
	if (n > 0)
		t->end += n;
	va_end(again);
	return n;
}

void finish(struct text *t)
{
	*t->end = '\0';
}

/* The second try has no more room than the first. */
struct line {
	char *start, *stop;
	size_t size;
};

int append_in_vain(struct line *t, const char *fmt, va_list ap)
{
	int left = t->size - (t->stop - t->start), n;
	va_list again;

	va_copy(again, ap);
	n = vsnprintf(t->stop, left, fmt, ap);
	if (n >= left) {
		memmove(t->start, t->stop, 1);
		n = vsnprintf(t->stop, left, fmt, again);
	}
	if (n > 0)
		t->stop += n;
	va_end(again);
	*t->stop = '\0'; // EXPECT: return-domain
	return n;
}

/* Room for one text is not room for another. */
char *asks_for_another(const char *first, const char *second)
{
	char small[16], *p;
	int n = snprintf(small, sizeof(small), "%s", first);

	if (n < 0)
		return NULL;
	p = malloc(n + 1);
	if (!p)
		return NULL;
	n = snprintf(p, n + 1, "%s", second);
	p[n] = '\0'; // EXPECT: return-domain
	return p;
}

char *asks_again(const char *first)
{
	char small[16], *p;
	int n = snprintf(small, sizeof(small), "%s", first);

	if (n < 0)
		return NULL;
	p = malloc(n + 1);
	if (!p)
		return NULL;
	n = snprintf(p, n + 1, "%s", first);
	p[n] = '\0';
	return p;
}
