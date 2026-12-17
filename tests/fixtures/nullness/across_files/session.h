struct session { int uid; };
struct session *session_get(int id);
static inline int session_uid(struct session *s)
{
	return s->uid; // EXPECT: nullness
}
