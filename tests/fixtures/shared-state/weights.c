/* One rule, broken in ways that matter more or less. */
#include <pthread.h>
#include <stdio.h>

struct acc {
    pthread_mutex_t mu;
    long sum;
    int kind[5];
};

void acc_add(struct acc *a, long v)
{
    pthread_mutex_lock(&a->mu);
    a->sum += v;
    pthread_mutex_unlock(&a->mu);
}
void acc_sub(struct acc *a, long v)
{
    pthread_mutex_lock(&a->mu);
    a->sum -= v;
    pthread_mutex_unlock(&a->mu);
}
void acc_neg(struct acc *a)
{
    pthread_mutex_lock(&a->mu);
    a->sum = -a->sum;
    pthread_mutex_unlock(&a->mu);
}
void acc_zero(struct acc *a)
{
    pthread_mutex_lock(&a->mu);
    a->sum = 0;
    pthread_mutex_unlock(&a->mu);
}
long acc_get(struct acc *a)
{
    long v;
    pthread_mutex_lock(&a->mu);
    v = a->sum;
    pthread_mutex_unlock(&a->mu);
    return v;
}
void acc_print(struct acc *a)
{
    pthread_mutex_lock(&a->mu);
    printf("%ld\n", a->sum);
    pthread_mutex_unlock(&a->mu);
}

void after_unlock(struct acc *a)
{
    acc_add(a, 1);
    pthread_mutex_lock(&a->mu);
    pthread_mutex_unlock(&a->mu);
    a->sum = 1; // EXPECT: shared-state
}
void far_away(struct acc *a)
{
    a->sum = 2; // EXPECT: shared-state
}
void withdraw(struct acc *a, long v)
{
    if (a->sum < v) // EXPECT: shared-state
        return;
    pthread_mutex_lock(&a->mu);
    a->sum -= v;
    pthread_mutex_unlock(&a->mu);
}
long statistics(struct acc *a)
{
    return a->sum; // EXPECT: shared-state
}
