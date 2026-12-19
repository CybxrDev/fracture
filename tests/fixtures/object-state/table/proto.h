enum phase { P_NONE, P_GREETED, P_KEYED, P_OPEN };
struct session {
    enum phase phase;
    int authed;
    int packets;
    char *name;
};
typedef int (*handler)(int type, void *ctx);
int on_greet(int, void *);
int on_key(int, void *);
int on_open(int, void *);
int on_login(int, void *);
int on_jump(int, void *);
int on_ping(int, void *);
int on_exec(int, void *);
int on_exec_early(int, void *);
int run_command(struct session *, int);
