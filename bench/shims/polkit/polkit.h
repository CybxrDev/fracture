#include <glib/gi18n.h>
typedef struct _PolkitAuthority PolkitAuthority; typedef struct _PolkitAuthorizationResult PolkitAuthorizationResult;
typedef struct _PolkitSubject PolkitSubject; typedef struct _PolkitDetails PolkitDetails; typedef struct _PolkitActionDescription PolkitActionDescription;
#define POLKIT_UNIX_PROCESS(x) (x)
#define POLKIT_CHECK_AUTHORIZATION_FLAGS_ALLOW_USER_INTERACTION 1
#define POLKIT_CHECK_AUTHORIZATION_FLAGS_NONE 0
PolkitAuthority *polkit_authority_get_sync(void *c, GError **e); PolkitDetails *polkit_details_new(void);
void polkit_details_insert(PolkitDetails *d, const gchar *k, const gchar *v);
GList *polkit_authority_enumerate_actions_sync(PolkitAuthority *a, void *c, GError **e);
const gchar *polkit_action_description_get_action_id(PolkitActionDescription *d);
const gchar *polkit_action_description_get_annotation(PolkitActionDescription *d, const gchar *k);
PolkitSubject *polkit_unix_process_new_for_owner(gint pid, guint64 start, gint uid); PolkitSubject *polkit_unix_process_new(gint pid);
guint64 polkit_unix_process_get_start_time(PolkitSubject *p);
PolkitAuthorizationResult *polkit_authority_check_authorization_sync(PolkitAuthority *a, PolkitSubject *s, const gchar *id, PolkitDetails *d, int f, void *c, GError **e);
gboolean polkit_authorization_result_get_is_authorized(PolkitAuthorizationResult *r); gboolean polkit_authorization_result_get_is_challenge(PolkitAuthorizationResult *r);
PolkitDetails *polkit_authorization_result_get_details(PolkitAuthorizationResult *r); const gchar *polkit_details_lookup(PolkitDetails *d, const gchar *k);
gboolean polkit_authorization_result_get_dismissed(PolkitAuthorizationResult *r);
