/* Exhaustive search for pairs (f, f') on {0,1}^k: deg_2 f <= d, f' = f xor [x=0], deg_3 f' <= D, f(0)=0.
 * Mode "glue": read representatives of the classes on 5 variables, list their extensions to 6 variables,
 * and glue ordered pairs (a<=b) of extensions along the common 5-variable face into 7-variable solutions.
 * Mode "ext8": read 7-variable solutions and extend each by an eighth variable.
 * Functions are truth tables indexed by the bit mask of the input set. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef struct { uint64_t w[4]; } u256;
static int d, D;
static int pc[256];
static uint64_t ev6[64], od6[64], pr6[64];
static u128 ev7[128], od7[128], pr7[128];
static u256 ev8[256], od8[256], pr8[256];
static inline int pop128(u128 x){ return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64)); }
static inline int pop256and(const u256 *a, const u256 *b){
    return __builtin_popcountll(a->w[0] & b->w[0]) + __builtin_popcountll(a->w[1] & b->w[1])
         + __builtin_popcountll(a->w[2] & b->w[2]) + __builtin_popcountll(a->w[3] & b->w[3]);
}
static uint64_t *L; static size_t Ln, Lcap;
static unsigned long long nodes6, nodes7, nodes8, nsol7, nsol8;
static FILE *out;
static void dfs6(int W, uint64_t bits){
    if (W == 32){ if (Ln == Lcap){ Lcap = Lcap ? 2 * Lcap : 256; L = realloc(L, Lcap * 8); } L[Ln++] = bits; return; }
    int S = W | 32, p = pc[S], lo, hi; nodes6++;
    if (p <= d){ lo = 0; hi = 1; } else { lo = hi = __builtin_popcountll(bits & pr6[S]) & 1; }
    for (int v = lo; v <= hi; v++){
        uint64_t nb = bits | ((uint64_t)v << S);
        if (p > D){
            uint64_t ap = nb ^ 1ULL;
            int s = __builtin_popcountll(ap & ev6[S]) - __builtin_popcountll(ap & od6[S]) + 300;
            if (s % 3) continue;
        }
        dfs6(W + 1, nb);
    }
}
static void dfs7(int W, u128 bits){
    if (W == 32){ nsol7++; fprintf(out, "%016llx %016llx\n", (unsigned long long)(bits >> 64), (unsigned long long)bits); return; }
    int S = W | 96, p = pc[S], lo, hi; nodes7++;
    if (p <= d){ lo = 0; hi = 1; } else { lo = hi = pop128(bits & pr7[S]) & 1; }
    for (int v = lo; v <= hi; v++){
        u128 nb = bits | ((u128)v << S);
        if (p > D){
            u128 ap = nb ^ (u128)1;
            int s = pop128(ap & ev7[S]) - pop128(ap & od7[S]) + 300;
            if (s % 3) continue;
        }
        dfs7(W + 1, nb);
    }
}
static void dfs8(int W, u256 bits){
    if (W == 128){ nsol8++; printf("SOLUTION8 %016llx %016llx %016llx %016llx\n", (unsigned long long)bits.w[3], (unsigned long long)bits.w[2], (unsigned long long)bits.w[1], (unsigned long long)bits.w[0]); return; }
    int S = W | 128, p = pc[S], lo, hi; nodes8++;
    if (p <= d){ lo = 0; hi = 1; } else { lo = hi = pop256and(&bits, &pr8[S]) & 1; }
    for (int v = lo; v <= hi; v++){
        u256 nb = bits; nb.w[S >> 6] |= ((uint64_t)v << (S & 63));
        if (p > D){
            u256 ap = nb; ap.w[0] ^= 1ULL;
            int s = pop256and(&ap, &ev8[S]) - pop256and(&ap, &od8[S]) + 600;
            if (s % 3) continue;
        }
        dfs8(W + 1, nb);
    }
}
int main(int argc, char **argv){
    if (argc < 5){ fprintf(stderr, "usage: glue d D mode infile [outfile mod res]\n"); return 1; }
    d = atoi(argv[1]); D = atoi(argv[2]);
    for (int S = 0; S < 256; S++){
        pc[S] = __builtin_popcount(S);
        int V = S;
        while (1){
            int e = (__builtin_popcount(V) & 1) == 0;
            if (e) ev8[S].w[V >> 6] |= 1ULL << (V & 63); else od8[S].w[V >> 6] |= 1ULL << (V & 63);
            if (V != S) pr8[S].w[V >> 6] |= 1ULL << (V & 63);
            if (S < 128){ if (e) ev7[S] |= (u128)1 << V; else od7[S] |= (u128)1 << V; if (V != S) pr7[S] |= (u128)1 << V; }
            if (S < 64){ if (e) ev6[S] |= 1ULL << V; else od6[S] |= 1ULL << V; if (V != S) pr6[S] |= 1ULL << V; }
            if (V == 0) break;
            V = (V - 1) & S;
        }
    }
    FILE *in = fopen(argv[4], "r"); if (!in){ perror("in"); return 1; }
    if (!strcmp(argv[3], "glue")){
        out = fopen(argv[5], "w"); int mod = atoi(argv[6]), res = atoi(argv[7]);
        unsigned long long c; long idx = 0, done = 0; unsigned long long pairs = 0, maxL = 0;
        while (fscanf(in, "%llu", &c) == 1){
            if ((idx++ % mod) != res) continue;
            Ln = 0; dfs6(0, (uint64_t)c);
            if (Ln > maxL) maxL = Ln;
            for (size_t a = 0; a < Ln; a++) for (size_t b = a; b < Ln; b++){
                u128 bits = (u128)L[a] | ((u128)(L[b] >> 32) << 64);
                pairs++; dfs7(0, bits);
            }
            if ((++done % 2000) == 0){ fprintf(stderr, "done %ld classes, pairs %llu, sol7 %llu\n", done, pairs, nsol7); fflush(out); }
        }
        fclose(out);
        printf("glue d=%d D=%d res=%d/%d: classes %ld, maxL %llu, pairs %llu, nodes6 %llu, nodes7 %llu, solutions7 %llu\n", d, D, res, mod, done, maxL, pairs, nodes6, nodes7, nsol7);
    } else {
        unsigned long long hi, lo; long n = 0;
        while (fscanf(in, "%llx %llx", &hi, &lo) == 2){
            u256 b; b.w[0] = lo; b.w[1] = hi; b.w[2] = 0; b.w[3] = 0; n++;
            dfs8(0, b);
        }
        printf("ext8 d=%d D=%d: bases %ld, nodes8 %llu, solutions8 %llu\n", d, D, n, nodes8, nsol8);
    }
    return 0;
}
