// -1 only says that the address family is unknown. A constant one is not.
#include <arpa/inet.h>
#include <sys/socket.h>

int is_address(const char *text) {
    struct in_addr a;
    struct in6_addr b;
    if (inet_pton(AF_INET, text, &a))
        return 1;
    if (!inet_pton(AF_INET6, text, &b))
        return 0;
    return 1;
}

// Here the caller chooses it.
int is_address_of(int family, const char *text, void *out) {
    if (!inet_pton(family, text, out)) // EXPECT: return-domain
        return 0;
    return 1;
}
