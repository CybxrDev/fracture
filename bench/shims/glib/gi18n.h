#ifndef SHIM_GLIB_H
#define SHIM_GLIB_H
#include <stddef.h>
typedef char gchar; typedef int gint; typedef unsigned int guint; typedef int gboolean;
typedef unsigned long gsize; typedef long gssize; typedef void *gpointer; typedef const void *gconstpointer;
typedef unsigned int guint32; typedef unsigned long long guint64; typedef unsigned long gulong;
typedef struct _GError { guint32 domain; gint code; gchar *message; } GError;
typedef struct _GPtrArray { gpointer *pdata; guint len; } GPtrArray;
typedef struct _GList { gpointer data; struct _GList *next, *prev; } GList;
typedef struct _GString { gchar *str; gsize len, allocated_len; } GString;
typedef struct _GIOChannel GIOChannel; typedef struct _GMainLoop GMainLoop; typedef struct _GVariant GVariant;
typedef void (*GDestroyNotify)(gpointer); typedef void (*GFunc)(gpointer, gpointer);
#ifndef TRUE
#define TRUE 1
#define FALSE 0
#endif
#define _(s) (s)
#define N_(s) (s)
#define G_N_ELEMENTS(a) (sizeof(a) / sizeof((a)[0]))
#define G_STRFUNC __func__
#define G_GNUC_PRINTF(a, b) __attribute__((format(printf, a, b)))
#define G_FILE_TEST_IS_REGULAR 1
#define G_DIR_SEPARATOR '/'
#define g_assert(e) do { if (!(e)) __builtin_trap(); } while (0)
#define g_assert_not_reached() __builtin_trap()
#define g_return_val_if_fail(e, v) do { if (!(e)) return (v); } while (0)
#define g_new0(t, n) ((t *) g_malloc0(sizeof(t) * (n)))
#define g_warning(...) g_printerr(__VA_ARGS__)
/* These abort on failure and never return NULL for a non-zero size. */
gpointer g_malloc0(gsize n) __attribute__((returns_nonnull));
gchar *g_strdup(const gchar *s); gchar *g_strdup_printf(const gchar *f, ...); gchar *g_strdup_vprintf(const gchar *f, __builtin_va_list a);
gchar *g_strndup(const gchar *s, gsize n); gchar *g_strjoin(const gchar *sep, ...);
gchar *g_find_program_in_path(const gchar *p); gchar *g_strjoinv(const gchar *sep, gchar **v); gchar *g_strrstr(const gchar *h, const gchar *n);
gchar **g_strsplit(const gchar *s, const gchar *d, gint max); guint g_strv_length(gchar **v); void g_strfreev(gchar **v);
void g_free(gpointer p); void g_error_free(GError *e); void g_clear_error(GError **e); void g_object_unref(gpointer o); gpointer g_object_ref(gpointer o);
void g_print(const gchar *f, ...); void g_printerr(const gchar *f, ...);
const gchar *g_getenv(const gchar *n); gboolean g_setenv(const gchar *n, const gchar *v, gboolean o); void g_unsetenv(const gchar *n);
const gchar *g_strerror(gint e); gboolean g_str_has_prefix(const gchar *s, const gchar *p); gboolean g_str_has_suffix(const gchar *s, const gchar *p);
gboolean g_file_get_contents(const gchar *f, gchar **c, gsize *l, GError **e); gboolean g_file_test(const gchar *f, int t);
gboolean g_path_is_absolute(const gchar *f); gchar *g_path_get_basename(const gchar *f); gchar *g_get_current_dir(void);
GPtrArray *g_ptr_array_new(void); GPtrArray *g_ptr_array_new_with_free_func(GDestroyNotify f); void g_ptr_array_add(GPtrArray *a, gpointer p);
gpointer *g_ptr_array_free(GPtrArray *a, gboolean seg); void g_ptr_array_unref(GPtrArray *a); void g_type_init(void); void g_log_set_default_handler(void *, void *);
GString *g_string_new(const gchar *s); GString *g_string_append(GString *s, const gchar *v); gchar *g_string_free(GString *s, gboolean seg);
void g_list_free(GList *l); void g_list_free_full(GList *l, GDestroyNotify f); void g_list_foreach(GList *l, void *f, gpointer d); gint g_strcmp0(const gchar *a, const gchar *b);
#endif
