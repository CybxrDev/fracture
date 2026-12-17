#include "session.h"

static struct session sessions[2];

struct session *session_get(int id)
{
	if (id < 0 || id > 1)
		return 0;
	return &sessions[id];
}
