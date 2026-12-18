/* Search for U-invariant perfect starters in Z_n.
 *
 * Usage: search n u seed node_limit [out_file]
 *   n odd, u a unit mod n of odd order m generating an admissible subgroup U
 *   (gcd(u^k-1,n)=1 for 0<k<m). seed=0 gives deterministic candidate order.
 * Exit codes: 0 = solution written, 2 = node limit reached, 3 = exhausted.
 *
 * Exact cover (Maciosowski arXiv:2610.20408 Lemma 2.15): choose (n-1)/(2m)
 * pair-orbits covering all vertex U-orbits and all difference G-orbits,
 * G=<-1,U>. Hamiltonicity pruning: for each condition d (one per G-orbit),
 * maintain the path components of F_0 u F_d via endpoint partners; reject
 * any partial choice closing a non-spanning cycle.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static int n, m, nv, ng;
static int U[64];
static int *vorb;      /* vorb[x] for x in 1..n-1 */
static int *vrep;      /* representative element of vertex orbit */
static int *gorb;      /* gorb[d] for d in 1..n-1 */
static int *Drep;      /* condition representatives, ng of them */

typedef struct { int A, B, g, x, y; } Item;
static Item *items;
static int nitems;
static int **adj;      /* adj[A] = item indices incident to vertex-orbit A */
static int *adjlen;
static int **adjG;     /* adjG[g] = item indices with difference-orbit g */
static int *adjGlen;

static char *covV, *covG;
static int *chosen;
static int nchosen;

/* endpoint-partner state per condition c, vertices 0..n (n = infinity) */
static int *partner;   /* partner[c*(n+1)+v] */
static int *psize;     /* path size stored at current endpoints */

typedef struct { int idx, oldp, olds; } LogEnt;
static LogEnt *logbuf;
static long logtop, logcap;

static uint64_t rngs[4];
static int use_rand;
static uint64_t nextrand(void) {
    uint64_t z = (rngs[0] += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static long long nodes, node_limit;
static int aborted;
static long long maxdepth_seen;

static void log_push(int idx) {
    if (logtop >= logcap) {
        logcap = logcap ? logcap * 2 : (1 << 20);
        logbuf = realloc(logbuf, logcap * sizeof(LogEnt));
        if (!logbuf) { fprintf(stderr, "oom log\n"); exit(1); }
    }
    logbuf[logtop].idx = idx;
    logbuf[logtop].oldp = partner[idx];
    logbuf[logtop].olds = psize[idx];
    logtop++;
}
static void rollback(long checkpoint) {
    while (logtop > checkpoint) {
        logtop--;
        partner[logbuf[logtop].idx] = logbuf[logtop].oldp;
        psize[logbuf[logtop].idx] = logbuf[logtop].olds;
    }
}

/* add edge (x,y) in condition c. Return 0 if it closes a non-spanning cycle. */
static inline int add_edge(int c, int x, int y) {
    int base = c * (n + 1);
    int px = partner[base + x];
    if (px == y && x != y) {
        if (psize[base + x] == n + 1) {
            /* spanning cycle closes: seal endpoints */
            log_push(base + x); log_push(base + y);
            partner[base + x] = -1; partner[base + y] = -1;
            return 1;
        }
        return 0;
    }
    int py = partner[base + y];
    int ex = px, ey = py; /* far endpoints (partner of endpoint; self if isolated) */
    int sx = psize[base + ex], sy = psize[base + ey];
    log_push(base + ex);
    if (ey != ex) log_push(base + ey);
    partner[base + ex] = ey;
    partner[base + ey] = ex;
    psize[base + ex] = sx + sy;
    psize[base + ey] = sx + sy;
    return 1;
}

/* add all edges of an item across all conditions; rollback on failure */
static int cond_limit = 1000000;
static int apply_item(const Item *it, long checkpoint) {
    int clim = cond_limit < ng ? cond_limit : ng;
    for (int c = 0; c < clim; c++) {
        int d = Drep[c];
        for (int t = 0; t < m; t++) {
            int x = U[t] * it->x % n;
            int y = U[t] * it->y % n;
            if (!add_edge(c, x, y)) { rollback(checkpoint); return 0; }
            int xd = x + d; if (xd >= n) xd -= n;
            int yd = y + d; if (yd >= n) yd -= n;
            if (!add_edge(c, xd, yd)) { rollback(checkpoint); return 0; }
        }
    }
    return 1;
}

static FILE *outfile;
static void report_solution(void) {
    for (int i = 0; i < nchosen; i++) {
        const Item *it = &items[chosen[i]];
        fprintf(outfile, "%d %d\n", it->x, it->y);
    }
    fflush(outfile);
}

/* DLX-style incremental column counts. Columns 0..nv-1 are vertex-orbits,
   nv..nv+ng-1 are diff-orbits. itemActive[i]=1 iff no chosen item shares a
   column with i. cntCol[c] = number of active items covering column c. */
static int ncols;
static int **col_items;
static int *col_len;
static int *cntCol;
static char *colCov;
static char *itemActive;
static int *deact_stack;
static long deact_top;
static int branch_mode = 0; /* 0=MRV, 1=static vertex-first, 2=static diff-first */

static inline void item_cols_of(const Item *it, int cols[3]) {
    cols[0] = it->A; cols[1] = it->B; cols[2] = nv + it->g;
}
static void cover_item(int ii) {
    int cols[3]; item_cols_of(&items[ii], cols);
    for (int ci = 0; ci < 3; ci++) {
        int col = cols[ci];
        colCov[col] = 1;
        for (int k = 0; k < col_len[col]; k++) {
            int j = col_items[col][k];
            if (!itemActive[j]) continue;
            itemActive[j] = 0;
            deact_stack[deact_top++] = j;
            int c2[3]; item_cols_of(&items[j], c2);
            cntCol[c2[0]]--; cntCol[c2[1]]--; cntCol[c2[2]]--;
        }
    }
}
static void uncover_item(int ii, long checkpoint) {
    while (deact_top > checkpoint) {
        int j = deact_stack[--deact_top];
        itemActive[j] = 1;
        int c2[3]; item_cols_of(&items[j], c2);
        cntCol[c2[0]]++; cntCol[c2[1]]++; cntCol[c2[2]]++;
    }
    int cols[3]; item_cols_of(&items[ii], cols);
    colCov[cols[0]] = 0; colCov[cols[1]] = 0; colCov[cols[2]] = 0;
}

static int candbuf[8192];

static int dfs(void) {
    if (aborted) return 0;
    if (++nodes > node_limit) { aborted = 1; return 0; }
    if (nchosen == ng) return 1;
    if (nchosen > maxdepth_seen) maxdepth_seen = nchosen;

    int bestcol = -1, bestcnt = 1 << 30;
    if (branch_mode == 1 || branch_mode == 2) {
        /* static order: first uncovered column; still detect zero-count columns */
        for (int c = 0; c < ncols; c++) {
            if (colCov[c]) continue;
            if (cntCol[c] == 0) return 0;
        }
        if (branch_mode == 1) {
            for (int c = 0; c < ncols && bestcol < 0; c++) if (!colCov[c]) bestcol = c;
        } else {
            for (int c = nv; c < ncols && bestcol < 0; c++) if (!colCov[c]) bestcol = c;
            for (int c = 0; c < nv && bestcol < 0; c++) if (!colCov[c]) bestcol = c;
        }
        bestcnt = cntCol[bestcol];
    } else {
        for (int c = 0; c < ncols; c++) {
            if (colCov[c]) continue;
            int cnt = cntCol[c];
            if (cnt == 0) return 0;
            if (cnt < bestcnt) { bestcnt = cnt; bestcol = c; if (cnt == 1) break; }
        }
    }
    if (bestcol < 0) return 0;
    int nc = 0;
    for (int k = 0; k < col_len[bestcol]; k++) {
        int ii = col_items[bestcol][k];
        if (itemActive[ii]) candbuf[nc++] = ii;
    }
    if (use_rand) {
        for (int i = nc - 1; i > 0; i--) {
            int j = (int)(nextrand() % (uint64_t)(i + 1));
            int tmp = candbuf[i]; candbuf[i] = candbuf[j]; candbuf[j] = tmp;
        }
    }
    for (int ci = 0; ci < nc; ci++) {
        int ii = candbuf[ci];
        const Item *it = &items[ii];
        long lchk = logtop;
        if (!apply_item(it, lchk)) { if (aborted) return 0; continue; }
        long dchk = deact_top;
        cover_item(ii);
        chosen[nchosen++] = ii;
        if (dfs()) return 1;
        nchosen--;
        uncover_item(ii, dchk);
        rollback(lchk);
        if (aborted) return 0;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: search n u seed node_limit [out]\n"); return 1; }
    n = atoi(argv[1]);
    int u = atoi(argv[2]);
    uint64_t seed = strtoull(argv[3], NULL, 10);
    node_limit = atoll(argv[4]);
    const char *outpath = argc > 5 ? argv[5] : NULL;
    if (argc > 7) branch_mode = atoi(argv[7]);
    if (argc > 8) cond_limit = atoi(argv[8]);
    use_rand = seed != 0;
    rngs[0] = seed * 2685821657736338717ULL + 1;
    for (int i = 0; i < 8; i++) (void)nextrand();

    /* subgroup U = <u> */
    m = 0;
    int x = 1;
    do { U[m++] = x; x = x * u % n; } while (x != 1 && m < 64);
    if ((n - 1) % (2 * m)) { fprintf(stderr, "2m does not divide n-1\n"); return 1; }
    nv = (n - 1) / m;
    ng = (n - 1) / (2 * m);

    vorb = calloc(n, sizeof(int));
    vrep = calloc(nv, sizeof(int));
    int cnt = 0;
    for (int v = 1; v < n; v++) {
        if (vorb[v]) continue;
        cnt++;
        vrep[cnt - 1] = v;
        for (int t = 0; t < m; t++) vorb[U[t] * v % n] = cnt;
    }
    if (cnt != nv) { fprintf(stderr, "vertex orbit count mismatch %d != %d\n", cnt, nv); return 1; }
    for (int v = 1; v < n; v++) vorb[v]--; /* to 0-based */

    gorb = calloc(n, sizeof(int));
    Drep = calloc(ng, sizeof(int));
    cnt = 0;
    for (int v = 1; v < n; v++) {
        if (gorb[v]) continue;
        cnt++;
        Drep[cnt - 1] = v;
        for (int t = 0; t < m; t++) {
            gorb[U[t] * v % n] = cnt;
            gorb[(n - U[t] * v % n) % n] = cnt;
        }
    }
    if (cnt != ng) { fprintf(stderr, "G-orbit count mismatch %d != %d\n", cnt, ng); return 1; }
    for (int v = 1; v < n; v++) gorb[v]--;

    /* items: orbit-pair (A,B), alignment k */
    nitems = nv * (nv - 1) / 2 * m;
    items = calloc(nitems, sizeof(Item));
    int ii = 0;
    for (int A = 0; A < nv; A++) {
        for (int B = A + 1; B < nv; B++) {
            for (int k = 0; k < m; k++) {
                Item *it = &items[ii++];
                it->A = A; it->B = B;
                it->x = vrep[A];
                it->y = U[k] * vrep[B] % n;
                int d = (it->x - it->y) % n; if (d < 0) d += n;
                it->g = gorb[d];
            }
        }
    }
    adj = calloc(nv, sizeof(int *));
    adjlen = calloc(nv, sizeof(int));
    for (int i = 0; i < nitems; i++) { adjlen[items[i].A]++; adjlen[items[i].B]++; }
    for (int A = 0; A < nv; A++) { adj[A] = calloc(adjlen[A], sizeof(int)); adjlen[A] = 0; }
    for (int i = 0; i < nitems; i++) {
        adj[items[i].A][adjlen[items[i].A]++] = i;
        adj[items[i].B][adjlen[items[i].B]++] = i;
    }
    adjG = calloc(ng, sizeof(int *));
    adjGlen = calloc(ng, sizeof(int));
    for (int i = 0; i < nitems; i++) adjGlen[items[i].g]++;
    for (int g = 0; g < ng; g++) { adjG[g] = calloc(adjGlen[g], sizeof(int)); adjGlen[g] = 0; }
    for (int i = 0; i < nitems; i++) adjG[items[i].g][adjGlen[items[i].g]++] = i;

    ncols = nv + ng;
    col_items = calloc(ncols, sizeof(int *));
    col_len = calloc(ncols, sizeof(int));
    for (int A = 0; A < nv; A++) { col_items[A] = adj[A]; col_len[A] = adjlen[A]; }
    for (int g = 0; g < ng; g++) { col_items[nv + g] = adjG[g]; col_len[nv + g] = adjGlen[g]; }
    cntCol = calloc(ncols, sizeof(int));
    for (int c = 0; c < ncols; c++) cntCol[c] = col_len[c];
    colCov = calloc(ncols, 1);
    itemActive = calloc(nitems, 1);
    for (int i = 0; i < nitems; i++) itemActive[i] = 1;
    deact_stack = calloc((size_t)nitems * 4 + 1024, sizeof(int));
    covV = calloc(nv, 1); covG = calloc(ng, 1); /* unused in v4, kept for preset text below */
    chosen = calloc(ng, sizeof(int));
    partner = calloc((size_t)ng * (n + 1), sizeof(int));
    psize = calloc((size_t)ng * (n + 1), sizeof(int));
    for (int c = 0; c < ng; c++) {
        for (int v = 0; v <= n; v++) { partner[c * (n + 1) + v] = v; psize[c * (n + 1) + v] = 1; }
        /* infinity edges: F0: {0,inf}, Fd: {d,inf} */
        logtop = 0;
        if (!add_edge(c, 0, n) || !add_edge(c, Drep[c], n)) { fprintf(stderr, "init fail\n"); return 1; }
    }
    logtop = 0; /* init edges are permanent; discard their log entries */
    /* rebase: permanent state is current partner/psize; log only tracks search */

    /* optional preset items (argv[6]): file with "n u" then representative pairs */
    if (argc > 6 && argv[6][0] != '-') {
        FILE *pf = fopen(argv[6], "r");
        if (!pf) { fprintf(stderr, "cannot open preset %s\n", argv[6]); return 1; }
        int pn, pu;
        if (fscanf(pf, "%d %d", &pn, &pu) != 2 || pn != n) { fprintf(stderr, "preset header mismatch\n"); return 1; }
        int px, py, npreset = 0;
        while (fscanf(pf, "%d %d", &px, &py) == 2) {
            /* map pair {px,py} to its item: transform so first component is orbit rep */
            int A = vorb[px], B = vorb[py];
            if (A == B) { fprintf(stderr, "preset pair inside one orbit\n"); return 1; }
            int x = px, y = py;
            if (A > B) { int t; t = A; A = B; B = t; t = x; x = y; y = t; }
            int t;
            for (t = 0; t < m; t++) if (U[t] * x % n == vrep[A]) break;
            if (t == m) { fprintf(stderr, "preset transform fail\n"); return 1; }
            int y2 = U[t] * y % n;
            int k;
            for (k = 0; k < m; k++) if (U[k] * vrep[B] % n == y2) break;
            if (k == m) { fprintf(stderr, "preset alignment fail\n"); return 1; }
            /* locate item index for (A,B,k) via adjacency search on A */
            int found = -1;
            for (int i = 0; i < adjlen[A]; i++) {
                const Item *it = &items[adj[A][i]];
                if (it->A == A && it->B == B && it->x == vrep[A] && it->y == y2) { found = adj[A][i]; break; }
            }
            if (found < 0) { fprintf(stderr, "preset item not found\n"); return 1; }
            const Item *it = &items[found];
            if (!itemActive[found]) { fprintf(stderr, "preset conflict\n"); return 4; }
            long checkpoint = logtop;
            if (!apply_item(it, checkpoint)) { fprintf(stderr, "preset closes a cycle (item %d)\n", found); return 4; }
            cover_item(found);
            chosen[nchosen++] = found;
            npreset++;
        }
        fclose(pf);
        fprintf(stderr, "preset: %d items applied\n", npreset);
        /* preset log entries are permanent during search: rebase checkpoints by
           keeping logtop as-is; dfs rollback only rolls back to its own checkpoints */
    }

    outfile = outpath ? fopen(outpath, "w") : stdout;
    if (!outfile) { fprintf(stderr, "cannot open out\n"); return 1; }
    fprintf(stderr, "n=%d u=%d m=%d nv=%d ng(conditions)=%d items=%d seed=%llu\n",
            n, u, m, nv, ng, nitems, (unsigned long long)seed);
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    /* header must precede pairs if writing to file; write to stderr-safe order:
       we buffer solution pairs after header */
    fprintf(outfile, "%d %d\n", n, u);
    int ok = dfs();
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    if (ok) {
        report_solution();
        fprintf(stderr, "SOLUTION nodes=%lld time=%.2fs maxdepth=%lld\n", nodes, dt, maxdepth_seen);
        return 0;
    }
    fprintf(stderr, "%s nodes=%lld time=%.2fs maxdepth=%lld\n",
            aborted ? "LIMIT" : "EXHAUSTED", nodes, dt, maxdepth_seen);
    if (outpath) remove(outpath);
    return aborted ? 2 : 3;
}
