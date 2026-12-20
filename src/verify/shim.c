/* Loaded into the program that `fracture verify` runs, on macOS only. Built
 * for each run, with one of:
 *   FAIL_ALLOC    makes one allocation of the program's own code fail
 *   UNSAFE_CALL   the symbol of a function that a signal handler must not call;
 *                 calls to it below a signal handler are written down
 * FRACTURE_SHIM_DIR is where to leave files for Fracture. */
#include <dlfcn.h>
#include <errno.h>
#include <execinfo.h>
#include <fcntl.h>
#include <mach-o/dyld.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static char dir[1024];

/* Opens DIR/NAME.PID for appending. */
static int note(const char *name)
{
    char path[1100];
    snprintf(path, sizeof path, "%s/%s.%d", dir, name, (int)getpid());
    return open(path, O_WRONLY | O_CREAT | O_APPEND | O_NOFOLLOW, 0600);
}

/* Whether the code at `addr` is neither a system library's nor a sanitizer's. */
static int is_program(const void *addr, Dl_info *info)
{
    return dladdr(addr, info) && info->dli_fname &&
           strncmp(info->dli_fname, "/usr/lib/", 9) != 0 &&
           strncmp(info->dli_fname, "/System/", 8) != 0 &&
           !strstr(info->dli_fname, "/libclang_rt.");
}

#ifdef FAIL_ALLOC
static atomic_long count;
static long fail_at;

static int fails(const void *caller)
{
    Dl_info info;
    int fd;
    if (!fail_at || !is_program(caller, &info) || atomic_fetch_add(&count, 1) + 1 != fail_at)
        return 0;
    fd = note("failed");
    if (fd >= 0)
        close(fd);
    errno = ENOMEM;
    return 1;
}

#define CALLER __builtin_extract_return_addr(__builtin_return_address(0))
static void *my_malloc(size_t n) { return fails(CALLER) ? NULL : malloc(n); }
static void *my_calloc(size_t n, size_t m) { return fails(CALLER) ? NULL : calloc(n, m); }
static void *my_realloc(void *p, size_t n) { return fails(CALLER) ? NULL : realloc(p, n); }
static char *my_strdup(const char *s) { return fails(CALLER) ? NULL : strdup(s); }
static char *my_strndup(const char *s, size_t n) { return fails(CALLER) ? NULL : strndup(s, n); }

__attribute__((used, section("__DATA,__interpose"))) static const struct {
    const void *mine, *theirs;
} interpose[] = {
    { my_malloc, malloc }, { my_calloc, calloc }, { my_realloc, realloc },
    { my_strdup, strdup }, { my_strndup, strndup },
};
#endif

#ifdef UNSAFE_CALL
/* Writes one line per frame, from the caller to the handler: the image, its
 * load address and the address of the call. An empty line ends a stack. */
__attribute__((used)) static void check(void) __asm__("_fracture_check");
static void check(void)
{
    static atomic_bool busy;
    static char out[16384];
    void *frames[128];
    Dl_info info;
    size_t used = 0;
    int saved = errno, n, i, fd;

    /* Also stops at calls that this function makes. */
    if (atomic_exchange(&busy, 1))
        return;
    n = backtrace(frames, 128);
    /* 0 is this function and 1 the trampoline. */
    for (i = 2; i < n; i++) {
        if (i == 2 && !is_program(frames[i], &info))
            break;
        if (!dladdr(frames[i], &info) || !info.dli_fname)
            break;
        if (info.dli_sname && strcmp(info.dli_sname, "_sigtramp") == 0) {
            if ((fd = note("signal")) >= 0) {
                out[used++] = '\n';
                write(fd, out, used);
                close(fd);
            }
            break;
        }
        used += (size_t)snprintf(out + used, sizeof out - used, "%s\t%p\t%p\n", info.dli_fname,
                                 info.dli_fbase, (void *)((char *)frames[i] - 1));
        if (used >= sizeof out - 1)
            break;
    }
    atomic_store(&busy, 0);
    errno = saved;
}

/* Keeps every argument register, so it can stand in for any function. Some
 * functions have a second symbol, which the system headers choose. */
#if !defined(__arm64__)
#error "only written for arm64"
#endif
#define TRAMPOLINE(label, symbol)                                             \
    __asm__(".text\n.p2align 2\n" label ":\n"                                 \
            "stp x29, x30, [sp, #-16]!\n mov x29, sp\n sub sp, sp, #208\n"    \
            "stp x0, x1, [sp]\n stp x2, x3, [sp, #16]\n"                      \
            "stp x4, x5, [sp, #32]\n stp x6, x7, [sp, #48]\n"                 \
            "str x8, [sp, #64]\n"                                             \
            "stp q0, q1, [sp, #80]\n stp q2, q3, [sp, #112]\n"                \
            "stp q4, q5, [sp, #144]\n stp q6, q7, [sp, #176]\n"               \
            "bl _fracture_check\n"                                            \
            "ldp x0, x1, [sp]\n ldp x2, x3, [sp, #16]\n"                      \
            "ldp x4, x5, [sp, #32]\n ldp x6, x7, [sp, #48]\n"                 \
            "ldr x8, [sp, #64]\n"                                             \
            "ldp q0, q1, [sp, #80]\n ldp q2, q3, [sp, #112]\n"                \
            "ldp q4, q5, [sp, #144]\n ldp q6, q7, [sp, #176]\n"               \
            "mov sp, x29\n ldp x29, x30, [sp], #16\n"                         \
            "b " symbol "\n"                                                  \
            ".section __DATA,__interpose\n.p2align 3\n"                       \
            ".quad " label "\n.quad " symbol "\n.text\n")
TRAMPOLINE("_fracture_call", UNSAFE_CALL);
#ifdef UNSAFE_CALL_ALIAS
TRAMPOLINE("_fracture_call_alias", UNSAFE_CALL_ALIAS);
#endif
#endif

/* dyld lets the library loaded last replace a function. A sanitizer runtime
 * comes after this one, so start again with the order reversed. */
__attribute__((constructor)) static void start(int argc, char **argv)
{
    char self[24], program[4096], libraries[4096];
    const char *ordered = getenv("FRACTURE_SHIM_ORDERED"), *d = getenv("FRACTURE_SHIM_DIR");
    uint32_t i, size = sizeof program;
    Dl_info me;
    int fd;

    (void)argc;
    if (!d || strlen(d) >= sizeof dir)
        return;
    strcpy(dir, d);
    snprintf(self, sizeof self, "%d", (int)getpid());
    if (!ordered || strcmp(ordered, self) != 0) {
        for (i = 0; i < _dyld_image_count(); i++) {
            const char *name = _dyld_get_image_name(i);
            if (!name || !strstr(name, "/libclang_rt."))
                continue;
            if (!dladdr((void *)start, &me) || _NSGetExecutablePath(program, &size) != 0)
                return;
            snprintf(libraries, sizeof libraries, "%s:%s", name, me.dli_fname);
            setenv("DYLD_INSERT_LIBRARIES", libraries, 1);
            setenv("FRACTURE_SHIM_ORDERED", self, 1);
            execv(program, argv);
            return;
        }
    }
    if ((fd = note("loaded")) >= 0)
        close(fd);
#ifdef FAIL_ALLOC
    if ((d = getenv("FRACTURE_FAIL_ALLOC")))
        fail_at = atol(d);
#endif
}
