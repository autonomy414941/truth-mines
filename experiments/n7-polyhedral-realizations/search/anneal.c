/* Simulated annealing for points that give a polyhedral immersion of a triangulated surface: the same search as
 * realize.py, in C for speed. Nothing here is trusted; realize.py --floats rounds the points and verify.py checks
 * them exactly.
 *
 * Build: cc -O2 -o anneal anneal.c -lm
 * Usage: anneal SEED RESTARTS STEPS < triangulation
 * Input: n, the number of triangles m, then m triples of vertices in 0..n-1.
 * Output: one line of 3n floating-point coordinates when a restart ends with no crossing in any vertex star.
 */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#define MAXN 16
#define MAXT 64
#define MAXC 4096

static int n, m, tri[MAXT][3];
static int ncons, cfive[MAXC][5], cedge[MAXC][2];
static double pts[MAXN][3];
static int quad_index[MAXN][MAXN][MAXN][MAXN];
static int nquads, quads[MAXN * MAXN * MAXN * MAXN / 24 + 1][4];
static double dets[2000];
static unsigned long long rng_state;

static double uniform(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return (rng_state >> 11) * (1.0 / 9007199254740992.0);
}

static double gauss(void) {
    double u = uniform() + 1e-300, v = uniform();
    return sqrt(-2 * log(u)) * cos(2 * M_PI * v);
}

static double orient(const double *p, const double *q, const double *r, const double *s) {
    double ax = q[0] - p[0], ay = q[1] - p[1], az = q[2] - p[2];
    double bx = r[0] - p[0], by = r[1] - p[1], bz = r[2] - p[2];
    double cx = s[0] - p[0], cy = s[1] - p[1], cz = s[2] - p[2];
    return ax * (by * cz - bz * cy) - ay * (bx * cz - bz * cx) + az * (bx * cy - by * cx);
}

static int cmp_int(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }

static void add_constraint(int v, int a, int b, int c, int d, int e0, int e1) {
    int five[5] = {v, a, b, c, d};
    qsort(five, 5, sizeof(int), cmp_int);
    for (int k = 0; k < ncons; k++) {
        int same = 1;
        for (int i = 0; i < 5; i++) same &= cfive[k][i] == five[i];
        if (same && ((cedge[k][0] == e0 && cedge[k][1] == e1) || (cedge[k][0] == e1 && cedge[k][1] == e0))) return;
    }
    for (int i = 0; i < 5; i++) cfive[ncons][i] = five[i];
    cedge[ncons][0] = e0;
    cedge[ncons][1] = e1;
    ncons++;
}

/* 0 if the five points do not have the Radon partition edge | rest, else the smallest |lambda_i| over the sum. */
static double margin(int k) {
    double lam[5], total = 0, least = INFINITY;
    int sign_edge = 0, ok = 1;
    for (int i = 0; i < 5; i++) {
        int q[4], j = 0;
        for (int t = 0; t < 5; t++)
            if (t != i) q[j++] = cfive[k][t];
        lam[i] = ((i & 1) ? -1 : 1) * dets[quad_index[q[0]][q[1]][q[2]][q[3]]];
        total += fabs(lam[i]);
        if (fabs(lam[i]) < least) least = fabs(lam[i]);
    }
    for (int i = 0; i < 5; i++) {
        int x = cfive[k][i], in_edge = x == cedge[k][0] || x == cedge[k][1];
        int s = lam[i] > 0 ? 1 : -1;
        if (in_edge) {
            if (sign_edge == 0) sign_edge = s;
            else if (s != sign_edge) ok = 0;
        }
    }
    for (int i = 0; i < 5; i++) {
        int x = cfive[k][i], in_edge = x == cedge[k][0] || x == cedge[k][1];
        int s = lam[i] > 0 ? 1 : -1;
        if (!in_edge && s == sign_edge) ok = 0;
    }
    return ok ? (total > 0 ? least / total : 1.0) : 0.0;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "usage: anneal SEED RESTARTS STEPS < triangulation\n");
        return 2;
    }
    rng_state = 0x9E3779B97F4A7C15ULL ^ (unsigned long long)atoll(argv[1]) * 0xBF58476D1CE4E5B9ULL;
    int restarts = atoi(argv[2]);
    long steps = atol(argv[3]);
    if (scanf("%d %d", &n, &m) != 2 || n > MAXN || m > MAXT) return 2;
    for (int t = 0; t < m; t++)
        if (scanf("%d %d %d", &tri[t][0], &tri[t][1], &tri[t][2]) != 3) return 2;
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
            for (int c = b + 1; c < n; c++)
                for (int d = c + 1; d < n; d++) {
                    quads[nquads][0] = a, quads[nquads][1] = b, quads[nquads][2] = c, quads[nquads][3] = d;
                    quad_index[a][b][c][d] = nquads++;
                }
    for (int v = 0; v < n; v++) {
        int link[MAXT][2], deg = 0;
        for (int t = 0; t < m; t++) {
            int j = 0, other[2];
            for (int i = 0; i < 3; i++)
                if (tri[t][i] != v) other[j++] = tri[t][i];
            if (j == 2) link[deg][0] = other[0], link[deg][1] = other[1], deg++;
        }
        for (int i = 0; i < deg; i++)
            for (int j = i + 1; j < deg; j++) {
                int a = link[i][0], b = link[i][1], c = link[j][0], d = link[j][1];
                if (a == c || a == d || b == c || b == d) continue;
                add_constraint(v, a, b, c, d, a, b);
                add_constraint(v, a, b, c, d, c, d);
            }
    }
    static double cost_of[MAXC];
    for (int r = 0; r < restarts; r++) {
        for (int v = 0; v < n; v++)
            for (int i = 0; i < 3; i++) pts[v][i] = 2 * uniform() - 1;
        for (int q = 0; q < nquads; q++)
            dets[q] = orient(pts[quads[q][0]], pts[quads[q][1]], pts[quads[q][2]], pts[quads[q][3]]);
        double cost = 0, temperature = 0.02;
        for (int k = 0; k < ncons; k++) cost += cost_of[k] = margin(k);
        for (long step = 0; step < steps && cost > 0; step++) {
            int v = (int)(uniform() * n);
            double old[3], scale = 0.2 * (1.0 - (double)step / steps) + 0.005, saved[2000];
            int outside = 0;
            for (int i = 0; i < 3; i++) {
                old[i] = pts[v][i], pts[v][i] += scale * gauss();
                outside |= fabs(pts[v][i]) > 1.0;
            }
            if (outside) {
                for (int i = 0; i < 3; i++) pts[v][i] = old[i];
                continue;
            }
            for (int q = 0; q < nquads; q++)
                if (quads[q][0] == v || quads[q][1] == v || quads[q][2] == v || quads[q][3] == v) {
                    saved[q] = dets[q];
                    dets[q] = orient(pts[quads[q][0]], pts[quads[q][1]], pts[quads[q][2]], pts[quads[q][3]]);
                }
            double delta = 0, fresh[MAXC];
            for (int k = 0; k < ncons; k++) {
                int touches = 0;
                for (int i = 0; i < 5; i++) touches |= cfive[k][i] == v;
                fresh[k] = touches ? margin(k) : cost_of[k];
                delta += fresh[k] - cost_of[k];
            }
            if (delta <= 0 || uniform() < exp(-delta / temperature)) {
                cost = 0;
                for (int k = 0; k < ncons; k++) cost += cost_of[k] = fresh[k];
            } else {
                for (int i = 0; i < 3; i++) pts[v][i] = old[i];
                for (int q = 0; q < nquads; q++)
                    if (quads[q][0] == v || quads[q][1] == v || quads[q][2] == v || quads[q][3] == v)
                        dets[q] = saved[q];
            }
            temperature = 0.02 * pow(0.005, (double)step / steps);
        }
        if (cost == 0) {
            for (int v = 0; v < n; v++) printf("%.17g %.17g %.17g ", pts[v][0], pts[v][1], pts[v][2]);
            printf("\n");
            return 0;
        }
    }
    return 1;
}
