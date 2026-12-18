/* Simulated annealing for U-invariant perfect starters in Z_n.
 *
 * State: a perfect matching on the nv vertex U-orbits plus an alignment
 * k in Z_m for each matched edge, i.e. ng pair-orbits (items) whose pairs
 * always partition Z_n \ {0}. Cost = WD*(ng - #distinct diff-orbits)
 *   + sum over conditions d of (#cycles of F_0 u F_d - 1).
 * Cost 0 iff the items form a U-invariant perfect starter.
 *
 * Usage: anneal n u seed seconds out_file [WD] [T0]
 * Exit 0 on solution (written to out_file), 2 on time limit.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>

static int n, m, nv, ng;
static int U[64];
static int *vorb, *vrep, *gorb, *Drep;
static int *ix, *iy, *ig;      /* item data */
static int *base_id;           /* base_id[A*nv+B] for A<B */

/* state: ng edges */
static int *eA, *eB, *eK;      /* edge endpoints (eA<eB) and alignment */
static int *edge_of;           /* orbit -> edge index */
static int *Spar;              /* starter partner on Z_n (index 0 unused) */
static int *pair_edge;         /* x in 1..n-1 -> edge whose orbit pairs x */
static int *gcount;
static int distinct_g;
static int *p0arr, *pdarr;
static unsigned char *vis;

static uint64_t rs;
static uint64_t rnd(void) {
    uint64_t z = (rs += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static int rndint(int lim) { return (int)(rnd() % (uint64_t)lim); }
static double rnd01(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static int WD = 4;

static void rebuild_pairs(void) {
    for (int e = 0; e < ng; e++) {
        int id = base_id[eA[e] * nv + eB[e]] + eK[e];
        int x = ix[id], y = iy[id];
        for (int t = 0; t < m; t++) {
            int a = U[t] * x % n, b = U[t] * y % n;
            Spar[a] = b; Spar[b] = a;
            pair_edge[a] = e; pair_edge[b] = e;
        }
    }
}

static int eval_H(void) {
    /* assumes Spar current */
    const int INF = n;
    int Hexcess = 0;
    for (int c = 0; c < ng; c++) {
        int d = Drep[c];
        for (int v = 0; v < n; v++) p0arr[v] = (v == 0) ? INF : Spar[v];
        p0arr[INF] = 0;
        for (int v = 0; v < n; v++) {
            if (v == d) { pdarr[v] = INF; continue; }
            int w = Spar[v - d < 0 ? v - d + n : v - d] + d;
            pdarr[v] = w >= n ? w - n : w;
        }
        pdarr[INF] = d;
        memset(vis, 0, n + 1);
        int cycles = 0;
        for (int s = 0; s <= n; s++) {
            if (vis[s]) continue;
            cycles++;
            int v = s;
            do {
                vis[v] = 1;
                v = p0arr[v];
                vis[v] = 1;
                v = pdarr[v];
            } while (v != s);
        }
        Hexcess += cycles - 1;
    }
    return Hexcess;
}

static int full_cost(void) {
    rebuild_pairs();
    memset(gcount, 0, ng * sizeof(int));
    for (int e = 0; e < ng; e++) {
        int id = base_id[eA[e] * nv + eB[e]] + eK[e];
        gcount[ig[id]]++;
    }
    distinct_g = 0;
    for (int g = 0; g < ng; g++) if (gcount[g]) distinct_g++;
    return WD * (ng - distinct_g) + eval_H();
}

/* pick F0-edge items from two distinct cycles of condition c (both cycles
   non-spanning automatically when there are >=2). Returns 1 on success. */
static int bad_cycle_pair(int c, int *e1out, int *e2out) {
    const int INF = n;
    int d = Drep[c];
    for (int v = 0; v < n; v++) p0arr[v] = (v == 0) ? INF : Spar[v];
    p0arr[INF] = 0;
    for (int v = 0; v < n; v++) {
        if (v == d) { pdarr[v] = INF; continue; }
        int w = Spar[v - d < 0 ? v - d + n : v - d] + d;
        pdarr[v] = w >= n ? w - n : w;
    }
    pdarr[INF] = d;
    memset(vis, 0, n + 1);
    int firstcand[64]; int nfirst = 0;
    int found_e1 = -1;
    for (int s = 0; s <= n; s++) {
        if (vis[s]) continue;
        int cands[512]; int ncand = 0; int nvts = 0;
        int v = s;
        do {
            vis[v] = 1; nvts++;
            if (v != INF && v != 0 && ncand < 512) cands[ncand++] = pair_edge[v];
            v = p0arr[v];
            vis[v] = 1; nvts++;
            if (v != INF && v != 0 && ncand < 512) cands[ncand++] = pair_edge[v];
            v = pdarr[v];
        } while (v != s);
        if (nvts >= n + 1) return 0; /* single spanning cycle */
        if (found_e1 < 0) {
            if (ncand) { found_e1 = cands[rndint(ncand)]; nfirst = 1; }
        } else if (ncand) {
            *e1out = found_e1;
            *e2out = cands[rndint(ncand)];
            return *e1out != *e2out;
        }
    }
    (void)firstcand; (void)nfirst;
    return 0;
}

/* find an F0-edge item on a non-spanning cycle of condition c, or -1 */
static int bad_cycle_edge(int c) {
    const int INF = n;
    int d = Drep[c];
    for (int v = 0; v < n; v++) p0arr[v] = (v == 0) ? INF : Spar[v];
    p0arr[INF] = 0;
    for (int v = 0; v < n; v++) {
        if (v == d) { pdarr[v] = INF; continue; }
        int w = Spar[v - d < 0 ? v - d + n : v - d] + d;
        pdarr[v] = w >= n ? w - n : w;
    }
    pdarr[INF] = d;
    memset(vis, 0, n + 1);
    int cands[512]; int ncand = 0;
    for (int s = 0; s <= n; s++) {
        if (vis[s]) continue;
        int verts[1024]; int nvts = 0;
        int v = s;
        do {
            vis[v] = 1; verts[nvts++] = v;
            v = p0arr[v];
            vis[v] = 1; verts[nvts++] = v;
            v = pdarr[v];
        } while (v != s);
        if (nvts < n + 1) {
            for (int i = 0; i < nvts; i++)
                if (verts[i] != INF && verts[i] != 0 && ncand < 512)
                    cands[ncand++] = pair_edge[verts[i]];
        }
    }
    if (!ncand) return -1;
    return cands[rndint(ncand)];
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: anneal n u seed seconds out [WD] [T0]\n"); return 1; }
    n = atoi(argv[1]);
    int u = atoi(argv[2]);
    rs = strtoull(argv[3], NULL, 10) * 2685821657736338717ULL + 88172645463325252ULL;
    double seconds = atof(argv[4]);
    const char *outpath = argv[5];
    if (argc > 6) WD = atoi(argv[6]);
    double T0 = argc > 7 ? atof(argv[7]) : 1.5;
    for (int i = 0; i < 8; i++) (void)rnd();

    m = 0; int x = 1;
    do { U[m++] = x; x = x * u % n; } while (x != 1 && m < 64);
    if ((n - 1) % (2 * m)) { fprintf(stderr, "2m does not divide n-1\n"); return 1; }
    nv = (n - 1) / m; ng = (n - 1) / (2 * m);

    vorb = calloc(n, sizeof(int)); vrep = calloc(nv, sizeof(int));
    int cnt = 0;
    for (int v = 1; v < n; v++) {
        if (vorb[v]) continue;
        vrep[cnt] = v; cnt++;
        for (int t = 0; t < m; t++) vorb[U[t] * v % n] = cnt;
    }
    for (int v = 1; v < n; v++) vorb[v]--;
    gorb = calloc(n, sizeof(int)); Drep = calloc(ng, sizeof(int));
    cnt = 0;
    for (int v = 1; v < n; v++) {
        if (gorb[v]) continue;
        Drep[cnt] = v; cnt++;
        for (int t = 0; t < m; t++) { gorb[U[t] * v % n] = cnt; gorb[(n - U[t] * v % n) % n] = cnt; }
    }
    for (int v = 1; v < n; v++) gorb[v]--;

    int nitems = nv * (nv - 1) / 2 * m;
    ix = calloc(nitems, sizeof(int)); iy = calloc(nitems, sizeof(int)); ig = calloc(nitems, sizeof(int));
    base_id = calloc((size_t)nv * nv, sizeof(int));
    int id = 0;
    for (int A = 0; A < nv; A++) for (int B = A + 1; B < nv; B++) {
        base_id[A * nv + B] = id;
        for (int k = 0; k < m; k++, id++) {
            ix[id] = vrep[A];
            iy[id] = U[k] * vrep[B] % n;
            int d = (ix[id] - iy[id]) % n; if (d < 0) d += n;
            ig[id] = gorb[d];
        }
    }

    eA = calloc(ng, sizeof(int)); eB = calloc(ng, sizeof(int)); eK = calloc(ng, sizeof(int));
    edge_of = calloc(nv, sizeof(int));
    Spar = calloc(n, sizeof(int)); pair_edge = calloc(n, sizeof(int));
    gcount = calloc(ng, sizeof(int));
    p0arr = calloc(n + 1, sizeof(int)); pdarr = calloc(n + 1, sizeof(int));
    vis = calloc(n + 1, 1);

    /* random initial matching */
    int *perm = calloc(nv, sizeof(int));
    for (int i = 0; i < nv; i++) perm[i] = i;
    for (int i = nv - 1; i > 0; i--) { int j = rndint(i + 1); int t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
    for (int e = 0; e < ng; e++) {
        int A = perm[2 * e], B = perm[2 * e + 1];
        if (A > B) { int t = A; A = B; B = t; }
        eA[e] = A; eB[e] = B; eK[e] = rndint(m);
        edge_of[A] = e; edge_of[B] = e;
    }

    int cost = full_cost();
    int best = cost;
    int *bA = calloc(ng, sizeof(int)), *bB = calloc(ng, sizeof(int)), *bK = calloc(ng, sizeof(int));
    memcpy(bA, eA, ng * sizeof(int)); memcpy(bB, eB, ng * sizeof(int)); memcpy(bK, eK, ng * sizeof(int));
    fprintf(stderr, "n=%d u=%d m=%d nv=%d ng=%d WD=%d T0=%.2f initial cost=%d\n", n, u, m, nv, ng, WD, T0, cost);
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    long long steps = 0;
    const long long CYCLE = 4000000;
    long long step_in_cycle = 0;
    double T = T0;
    double curT0 = T0;
    /* saved state for one move (at most 2 edges) */
    int sA[2], sB[2], sK[2], sedge[2];
    while (1) {
        if ((steps & 4095) == 0) {
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double el = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
            if (el > seconds) break;
            T = curT0 * pow(0.02 / curT0, (double)step_in_cycle / (double)CYCLE);
        }
        steps++; step_in_cycle++;
        if (step_in_cycle >= CYCLE) {
            /* ILS restart: restore best state, then perturb */
            step_in_cycle = 0;
            memcpy(eA, bA, ng * sizeof(int)); memcpy(eB, bB, ng * sizeof(int)); memcpy(eK, bK, ng * sizeof(int));
            for (int A = 0; A < nv; A++) edge_of[A] = -1;
            for (int e = 0; e < ng; e++) { edge_of[eA[e]] = e; edge_of[eB[e]] = e; }
            curT0 = 0.7;
            int kicks = 1 + rndint(2);
            for (int kk = 0; kk < kicks; kk++) {
                int e1 = rndint(ng), e2 = rndint(ng - 1); if (e2 >= e1) e2++;
                int A1 = eA[e1], B1 = eB[e1], A2 = eA[e2], B2 = eB[e2];
                int nA1, nB1, nA2, nB2;
                if (rndint(2)) { nA1 = A1; nB1 = A2; nA2 = B1; nB2 = B2; }
                else           { nA1 = A1; nB1 = B2; nA2 = B1; nB2 = A2; }
                if (nA1 > nB1) { int t = nA1; nA1 = nB1; nB1 = t; }
                if (nA2 > nB2) { int t = nA2; nA2 = nB2; nB2 = t; }
                eA[e1] = nA1; eB[e1] = nB1; eK[e1] = rndint(m);
                eA[e2] = nA2; eB[e2] = nB2; eK[e2] = rndint(m);
                edge_of[nA1] = e1; edge_of[nB1] = e1; edge_of[nA2] = e2; edge_of[nB2] = e2;
            }
            cost = full_cost();
            fprintf(stderr, "ILS restart at steps=%lld best=%d perturbed cost=%d\n", steps, best, cost);
            continue;
        }
        int nsave;
        double r = rnd01();
        if (r < 0.35) {
            /* alignment change on one edge (half the time targeted) */
            int e;
            if (rnd01() < 0.6) {
                rebuild_pairs();
                e = bad_cycle_edge(rndint(ng));
                if (e < 0) e = rndint(ng);
            } else e = rndint(ng);
            nsave = 1; sedge[0] = e;
            sA[0] = eA[e]; sB[0] = eB[e]; sK[0] = eK[e];
            int nk = rndint(m - 1); if (nk >= eK[e]) nk++;
            eK[e] = nk;
        } else {
            /* partner swap of two edges */
            int e1 = -1, e2 = -1;
            if (rnd01() < 0.65) {
                rebuild_pairs();
                for (int tries = 0; tries < 4 && e1 < 0; tries++)
                    if (!bad_cycle_pair(rndint(ng), &e1, &e2)) { e1 = -1; e2 = -1; }
            }
            if (e1 < 0) {
                if (rnd01() < 0.4) {
                    rebuild_pairs();
                    e1 = bad_cycle_edge(rndint(ng));
                    if (e1 < 0) e1 = rndint(ng);
                } else e1 = rndint(ng);
                e2 = rndint(ng - 1); if (e2 >= e1) e2++;
            }
            nsave = 2; sedge[0] = e1; sedge[1] = e2;
            for (int i = 0; i < 2; i++) { sA[i] = eA[sedge[i]]; sB[i] = eB[sedge[i]]; sK[i] = eK[sedge[i]]; }
            int A1 = eA[e1], B1 = eB[e1], A2 = eA[e2], B2 = eB[e2];
            int nA1, nB1, nA2, nB2;
            if (rndint(2)) { nA1 = A1; nB1 = A2; nA2 = B1; nB2 = B2; }
            else           { nA1 = A1; nB1 = B2; nA2 = B1; nB2 = A2; }
            if (nA1 > nB1) { int t = nA1; nA1 = nB1; nB1 = t; }
            if (nA2 > nB2) { int t = nA2; nA2 = nB2; nB2 = t; }
            eA[e1] = nA1; eB[e1] = nB1; eK[e1] = rndint(m);
            eA[e2] = nA2; eB[e2] = nB2; eK[e2] = rndint(m);
            edge_of[nA1] = e1; edge_of[nB1] = e1; edge_of[nA2] = e2; edge_of[nB2] = e2;
        }
        int ncost = full_cost();
        int dc = ncost - cost;
        if (dc <= 0 || rnd01() < exp(-dc / T)) {
            cost = ncost;
            if (cost < best) {
                best = cost;
                memcpy(bA, eA, ng * sizeof(int)); memcpy(bB, eB, ng * sizeof(int)); memcpy(bK, eK, ng * sizeof(int));
                fprintf(stderr, "steps=%lld cost=%d (D=%d H=%d) best=%d T=%.3f\n", steps, cost, WD * (ng - distinct_g), cost - WD * (ng - distinct_g), best, T);
                if (best == 0) {
                    FILE *f = fopen(outpath, "w");
                    fprintf(f, "%d %d\n", n, u);
                    for (int e = 0; e < ng; e++) {
                        int iid = base_id[eA[e] * nv + eB[e]] + eK[e];
                        fprintf(f, "%d %d\n", ix[iid], iy[iid]);
                    }
                    fclose(f);
                    fprintf(stderr, "SOLUTION steps=%lld\n", steps);
                    return 0;
                }
            }
        } else {
            for (int i = 0; i < nsave; i++) {
                eA[sedge[i]] = sA[i]; eB[sedge[i]] = sB[i]; eK[sedge[i]] = sK[i];
                edge_of[sA[i]] = sedge[i]; edge_of[sB[i]] = sedge[i];
            }
        }
    }
    fprintf(stderr, "TIMEOUT steps=%lld best=%d final=%d\n", steps, best, cost);
    {
        char buf[1024];
        snprintf(buf, sizeof(buf), "%s.best", outpath);
        FILE *f = fopen(buf, "w");
        if (f) {
            fprintf(f, "%d %d\n", n, u);
            for (int e = 0; e < ng; e++) {
                int iid = base_id[bA[e] * nv + bB[e]] + bK[e];
                fprintf(f, "%d %d\n", ix[iid], iy[iid]);
            }
            fclose(f);
            fprintf(stderr, "best state (cost %d) written to %s\n", best, buf);
        }
    }
    return 2;
}
