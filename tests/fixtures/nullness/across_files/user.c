/* The mismatch joins three files: provider, caller and inline accessor. */
#include "session.h"

int current_uid(int id)
{
	return session_uid(session_get(id));
}

int current_uid_checked(int id)
{
	struct session *s = session_get(id);

	return s ? session_uid(s) : -1;
}
