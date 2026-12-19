/* The state is changed through a function. */
struct job { int phase; int done; };
enum { IDLE, PREPARED, RUNNING, FINISHED, BROKEN };

static void set_phase(struct job *j, int phase) { j->phase = phase; }

int prepare(struct job *j) { if (j->phase != IDLE) return -1; set_phase(j, PREPARED); return 0; }
int start(struct job *j) { if (j->phase != PREPARED) return -1; set_phase(j, RUNNING); return 0; }
int pause_(struct job *j) { if (j->phase != RUNNING) return -1; set_phase(j, PREPARED); return 0; }
int finish(struct job *j) { if (j->phase != RUNNING) return -1; set_phase(j, FINISHED); return 0; }
int collect(struct job *j) { if (j->phase != FINISHED) return -1; j->done = 1; return 0; }
int force(struct job *j)
{
    j->done = 0;
    set_phase(j, RUNNING); // EXPECT: object-state
    return 0;
}
/* Most code may break off at any time, although somebody asks for it later. */
void broken1(struct job *j) { j->phase = BROKEN; }
void broken2(struct job *j) { j->done = 0; j->phase = BROKEN; }
int repair(struct job *j) { if (j->phase != BROKEN) return -1; j->phase = PREPARED; return 0; }
