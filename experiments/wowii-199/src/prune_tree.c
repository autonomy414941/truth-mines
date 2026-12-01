/* geng PRUNE hook: reject a graph as soon as it has an induced tree on TREEK vertices that
   contains the newest vertex n-1 (the class "no induced tree on TREEK vertices" is hereditary,
   and geng calls PRUNE at every level, the level n-1 graph having passed already). */
#include "gtools.h"
#ifndef TREEK
#define TREEK 5
#endif
static unsigned int A[32];
static int ext(unsigned int mask, unsigned int forb, int size){
    if (size == TREEK) return 1;
    unsigned int one = 0, two = 0, mm = mask;
    while (mm){ int w = __builtin_ctz(mm); mm &= mm-1; two |= one & A[w]; one |= A[w]; }
    unsigned int cand = one & ~two & ~mask & ~forb;
    while (cand){ unsigned int v = cand & -cand; cand ^= v;
        if (ext(mask | v, forb, size+1)) return 1;
        forb |= v; }
    return 0;
}
int prune_tree(graph *g, int n, int maxn){
    if (n < TREEK) return 0;
    for (int i = 0; i < n; i++){ unsigned int a = 0; for (int j = 0; j < n; j++) if (i != j && ISELEMENT(&g[i], j)) a |= 1u << j; A[i] = a; }
    return ext(1u << (n-1), 0, 1);
}
