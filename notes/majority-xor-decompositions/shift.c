// Shift-invariant XOR decompositions of OR_k: a is an F_2 polynomial of degree <= d with a(0) = 0 whose coefficient
// of the monomial S depends only on the translation class of S inside {0,...,k-1}; b = OR_k xor a must have
// F_3-degree <= D.  Depth-first search over levels k = 1..kmax (level k fixes the coefficients of the sets
// containing 0 and k-1).  Optional reflection symmetry (coefficient of S equals that of its mirror image).
// usage: shift d D kmax refl [maxprint]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define KMAX 12
#define NW 64
typedef uint64_t u64;
static int d, D, kmax, refl, maxprint;
static int pc[1 << KMAX];
static u64 (*sub)[NW], (*ev)[NW], (*od)[NW];
static u64 bits[NW];
static unsigned long long nodes, count[KMAX + 2], printed;
static inline int par_and(const u64 *m, int S) { int nw = (S >> 6) + 1; u64 x = 0; for (int i = 0; i < nw; i++) x ^= bits[i] & m[i]; return __builtin_popcountll(x) & 1; }
static inline int signed_mod3(int S) {
    int nw = (S >> 6) + 1; int e = 0;
    u64 b0 = bits[0] ^ 1ULL;
    e += __builtin_popcountll(b0 & ev[S][0]) - __builtin_popcountll(b0 & od[S][0]);
    for (int i = 1; i < nw; i++) e += __builtin_popcountll(bits[i] & ev[S][i]) - __builtin_popcountll(bits[i] & od[S][i]);
    e %= 3; if (e < 0) e += 3; return e;
}
static inline int getbit(int S) { return (bits[S >> 6] >> (S & 63)) & 1; }
static inline void setbit(int S, int v) { if (v) bits[S >> 6] |= 1ULL << (S & 63); else bits[S >> 6] &= ~(1ULL << (S & 63)); }
static int mirror(int S, int k) { int r = 0; for (int i = 0; i < k; i++) if (S >> i & 1) r |= 1 << (k - 1 - i); return r; }
static void rec(int k, int W);
static void place(int k, int W, int S, int v) {
    setbit(S, v);
    if (pc[S] > D && (S & 1)) { if (signed_mod3(S)) { setbit(S, 0); return; } }
    rec(k, W + 1);
    setbit(S, 0);
}
static void rec(int k, int W) {
    int half = 1 << (k - 1);
    if (W == half) {
        count[k]++;
        if (k == kmax) {
            if (printed < (unsigned long long)maxprint) { printed++; printf("SOL k=%d:", k); for (int i = ((1 << k) - 1) >> 6; i >= 0; i--) printf(" %016llx", (unsigned long long)bits[i]); printf("\n"); }
            return;
        }
        rec(k + 1, 0); return;
    }
    int S = W | half; nodes++;
    int par = par_and(sub[S], S);   // bit S is currently 0, so this is the parity over proper subsets
    if (pc[S] <= d) {
        if (S & 1) {
            int m = refl ? mirror(S, k) : S;
            if (refl && m < S) { // coefficient tied to the mirror image, already fixed
                int c = par_and(sub[m], m);
                place(k, W, S, c ^ par);
            } else { place(k, W, S, 0); place(k, W, S, 1); }
        } else {
            int t = __builtin_ctz(S); int Sp = S >> t;
            int c = par_and(sub[Sp], Sp);
            place(k, W, S, c ^ par);
        }
    } else place(k, W, S, par);
}
int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: shift d D kmax refl [maxprint]\n"); return 1; }
    d = atoi(argv[1]); D = atoi(argv[2]); kmax = atoi(argv[3]); refl = atoi(argv[4]); maxprint = argc > 5 ? atoi(argv[5]) : 20;
    if (kmax > KMAX) return 1;
    int N = 1 << kmax;
    sub = calloc(N, sizeof *sub); ev = calloc(N, sizeof *ev); od = calloc(N, sizeof *od);
    for (int S = 0; S < N; S++) {
        pc[S] = __builtin_popcount(S);
        int V = S;
        for (;;) {
            sub[S][V >> 6] |= 1ULL << (V & 63);
            if (__builtin_popcount(V) & 1) od[S][V >> 6] |= 1ULL << (V & 63); else ev[S][V >> 6] |= 1ULL << (V & 63);
            if (V == 0) break;
            V = (V - 1) & S;
        }
    }
    memset(bits, 0, sizeof bits);
    rec(1, 0);
    for (int k = 1; k <= kmax; k++) printf("(d,D)=(%d,%d) refl=%d k=%d: %llu solutions\n", d, D, refl, k, count[k]);
    printf("nodes %llu\n", nodes);
    return 0;
}
