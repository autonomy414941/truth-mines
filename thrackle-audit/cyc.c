// Independent enumeration of thrackle combinatorial maps of the cycle C_n.
// Model: for each edge i (v_i -> v_{i+1}), a linear order of its k=n-3
// crossings; for each crossing pair a sign bit fixing the cyclic order of
// the 4 darts at the planarized crossing vertex. Faces are traced with the
// standard rotation-system successor succ(d) = next CCW dart after alpha(d)
// at head(d). Genus 0 iff #faces = 2 - V' + E'.
// Usage: ./cyc n [dumpfile]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, k, P, D;              // cycle length, crossings/edge, #pairs, #darts
static int partner[32][32];         // partner[i][t] = t-th crossing partner of edge i (sorted)
static int pairId[32][32];          // pairId[i][j] for i<j partners, else -1
static int perms[720][8];           // all perms of 0..k-1 (k<=6 here; k=3 used)
static int nperm;
static int ordE[32][8];             // chosen order: ordE[i][q] = partner edge at position q
static int posIn[32][32];           // posIn[i][j] = position q of j along i (partners only)
static unsigned long long signMask; // bit per pair id

static int dartIdx(int i, int s, int d) { return (i * (k + 1) + s) * 2 + d; }

// rotation lists rebuilt per pattern: for each dart r, nxt[r] = next CCW outgoing dart at tail(r)
static int nxt[4096];
static int headNodeKind[4096]; // not needed explicitly; succ computed directly

static void buildNext(void) {
    // original vertices V(t): outgoing darts: A=(t,0,fwd), B=((t-1+n)%n,k,bwd); deg 2: swap
    for (int t = 0; t < n; t++) {
        int A = dartIdx(t, 0, 0);
        int B = dartIdx((t - 1 + n) % n, k, 1);
        nxt[A] = B; nxt[B] = A;
    }
    // crossings: ordered pair (i,j), i<j, partners
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        int pid = pairId[i][j]; if (pid < 0) continue;
        int pi = posIn[i][j] + 1; // boundary index p in 1..k along i
        int pj = posIn[j][i] + 1;
        int iF = dartIdx(i, pi, 0), iB = dartIdx(i, pi - 1, 1);
        int jF = dartIdx(j, pj, 0), jB = dartIdx(j, pj - 1, 1);
        int cyc[4];
        if ((signMask >> pid) & 1ULL) { // sign + : [iF, jF, iB, jB]
            cyc[0]=iF; cyc[1]=jF; cyc[2]=iB; cyc[3]=jB;
        } else {                        // sign - : [iF, jB, iB, jF]
            cyc[0]=iF; cyc[1]=jB; cyc[2]=iB; cyc[3]=jF;
        }
        for (int t = 0; t < 4; t++) nxt[cyc[t]] = cyc[(t + 1) & 3];
    }
}

// returns #faces; fills faceSizes (sorted ascending) if non-NULL
static int countFaces(int *faceSizes, int *nfOut) {
    static char vis[4096];
    memset(vis, 0, (size_t)D);
    int nf = 0;
    for (int d0 = 0; d0 < D; d0++) if (!vis[d0]) {
        int d = d0, len = 0;
        while (!vis[d]) {
            vis[d] = 1; len++;
            int r = d ^ 1;          // alpha(d): same (i,s), flipped direction bit
            d = nxt[r];             // succ(d)
        }
        if (faceSizes) faceSizes[nf] = len;
        nf++;
    }
    if (nfOut) *nfOut = nf;
    return nf;
}

static int cmpInt(const void *a, const void *b) { return *(const int*)a - *(const int*)b; }

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: cyc n [dumpfile]\n"); return 2; }
    n = atoi(argv[1]);
    k = n - 3;
    if (n < 3 || n > 10 || k > 6) { fprintf(stderr, "n out of supported range\n"); return 2; }
    FILE *dump = (argc > 2) ? fopen(argv[2], "w") : NULL;
    // partners & pairs
    P = 0;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) pairId[i][j] = -1;
    for (int i = 0; i < n; i++) {
        int c = 0;
        for (int j = 0; j < n; j++) {
            if (j == i) continue;
            int dist = (j - i + n) % n; if (dist > n - dist) dist = n - dist;
            (void)dist;
            int adj = ((j - i + n) % n == 1) || ((i - j + n) % n == 1);
            if (!adj) partner[i][c++] = j;
        }
        if (c != k && !(n == 3 && c == 0)) { fprintf(stderr, "partner count mismatch\n"); return 2; }
    }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        int adj = ((j - i + n) % n == 1) || ((i - j + n) % n == 1);
        if (!adj) pairId[i][j] = P++;
    }
    D = n * (k + 1) * 2;
    int Vp = n + P, Ep = n * (k + 1);
    int Fsphere = 2 - Vp + Ep;
    printf("n=%d k=%d pairs=%d darts=%d V'=%d E'=%d F_sphere=%d\n", n, k, P, D, Vp, Ep, Fsphere);
    // perms of 0..k-1
    nperm = 0;
    {
        int a[8]; for (int t = 0; t < k; t++) a[t] = t;
        // iterative next_permutation
        for (;;) {
            for (int t = 0; t < k; t++) perms[nperm][t] = a[t];
            nperm++;
            int x = k - 2; while (x >= 0 && a[x] >= a[x + 1]) x--;
            if (x < 0) break;
            int y = k - 1; while (a[y] <= a[x]) y--;
            int tmp = a[x]; a[x] = a[y]; a[y] = tmp;
            for (int l = x + 1, r = k - 1; l < r; l++, r--) { tmp = a[l]; a[l] = a[r]; a[r] = tmp; }
        }
        if (k == 0) nperm = 1;
    }
    printf("perms per edge=%d  total patterns=%lld\n", nperm,
           (long long)0); // filled below
    long long totalOrders = 1; for (int i = 0; i < n; i++) totalOrders *= nperm;
    long long totalSigns = 1LL << P;
    printf("totalOrders=%lld totalSigns=%lld product=%lld\n", totalOrders, totalSigns, totalOrders * totalSigns);
    long long genus0 = 0;
    // face-multiset histogram (small: store as string keys via simple arrays)
    int histKeys[256][64]; int histLen[256]; long long histCnt[256]; int nhist = 0;
    int choice[32];
    for (long long code = 0; code < totalOrders; code++) {
        long long cc = code;
        for (int i = 0; i < n; i++) { choice[i] = (int)(cc % nperm); cc /= nperm; }
        for (int i = 0; i < n; i++) {
            for (int q = 0; q < k; q++) {
                int j = partner[i][perms[choice[i]][q]];
                ordE[i][q] = j; posIn[i][j] = q;
            }
        }
        for (long long sm = 0; sm < totalSigns; sm++) {
            signMask = (unsigned long long)sm;
            buildNext();
            int fs[512]; int nf = 0;
            countFaces(fs, &nf);
            if (nf == Fsphere) {
                genus0++;
                qsort(fs, (size_t)nf, sizeof(int), cmpInt);
                int found = -1;
                for (int h = 0; h < nhist; h++) if (histLen[h] == nf && memcmp(histKeys[h], fs, sizeof(int) * (size_t)nf) == 0) { found = h; break; }
                if (found < 0 && nhist < 256) { found = nhist++; histLen[found] = nf; memcpy(histKeys[found], fs, sizeof(int) * (size_t)nf); histCnt[found] = 0; }
                if (found >= 0) histCnt[found]++;
                if (dump) {
                    fprintf(dump, "orders:");
                    for (int i = 0; i < n; i++) { fprintf(dump, " ["); for (int q = 0; q < k; q++) fprintf(dump, "%d%s", ordE[i][q], q + 1 < k ? "," : ""); fprintf(dump, "]"); }
                    fprintf(dump, " signs=%lld faces:", sm);
                    for (int t = 0; t < nf; t++) fprintf(dump, " %d", fs[t]);
                    fprintf(dump, "\n");
                }
            }
        }
    }
    printf("GENUS0=%lld\n", genus0);
    for (int h = 0; h < nhist; h++) {
        printf("face-multiset count=%lld sizes:", histCnt[h]);
        for (int t = 0; t < histLen[h]; t++) printf(" %d", histKeys[h][t]);
        printf("\n");
    }
    if (dump) fclose(dump);
    return 0;
}
