typedef struct _PolkitAgentListener PolkitAgentListener;
#define POLKIT_AGENT_LISTENER(x) (x)
#define POLKIT_AGENT_REGISTER_FLAGS_RUN_IN_THREAD 1
PolkitAgentListener *polkit_agent_text_listener_new(void *c, GError **e);
gpointer polkit_agent_listener_register(PolkitAgentListener *l, int f, PolkitSubject *s, const gchar *p, void *c, GError **e);
gpointer polkit_agent_listener_register_with_options(PolkitAgentListener *l, int f, PolkitSubject *s, const gchar *p, GVariant *o, void *c, GError **e);
void polkit_agent_listener_unregister(gpointer h);
