// Exhaustive search over "R-systems": r points, permutation generators g_1..g_k
// (g_1 up to conjugacy), unordered merge pair {x,y}, distinct m,e, and a bijection
// gamma: R\{x,y} -> R\{m,e}. Requires every point reachable from m in D
// (arcs h->g(h), h->gamma(h) for h not in {x,y}).
// T = least length of a word whose hole set contains {x,y}, where holes evolve as
//   g:  H -> g(H)
//   c:  H -> {m} u gamma(H \ {x,y})      (start: H = empty set)
// Conjecture 2 restricted to automata with permutations + one rank-(n-1) letter
// is equivalent to T <= 2r-1 for all R-systems (n = r+1 in the extremal case).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
int r, k;
vector<vector<int>> perms;

int main(int argc, char** argv) {
    r = atoi(argv[1]); k = atoi(argv[2]); int nth = atoi(argv[3]);
    omp_set_num_threads(nth);
    vector<int> p(r); iota(p.begin(), p.end(), 0);
    do perms.push_back(p); while (next_permutation(p.begin(), p.end()));
    long long P = perms.size();
    // conjugacy class reps for g1 by cycle type
    map<vector<int>, int> seenType; vector<int> reps;
    for (int i = 0; i < P; i++) {
        vector<int> ct; vector<char> vis(r, 0);
        for (int s = 0; s < r; s++) if (!vis[s]) { int L = 0, t = s; while (!vis[t]) { vis[t] = 1; t = perms[i][t]; L++; } ct.push_back(L); }
        sort(ct.begin(), ct.end());
        if (!seenType.count(ct)) { seenType[ct] = i; reps.push_back(i); }
    }
    // configurations (x<y, m!=e, gamma)
    struct Cfg { int x, y, m, e; vector<int> gam; };
    vector<Cfg> cfgs;
    for (int x = 0; x < r; x++) for (int y = x + 1; y < r; y++)
        for (int m = 0; m < r; m++) for (int e = 0; e < r; e++) if (m != e) {
            vector<int> dom, cod;
            for (int s = 0; s < r; s++) { if (s != x && s != y) dom.push_back(s); if (s != m && s != e) cod.push_back(s); }
            vector<int> c2 = cod;
            do { Cfg C{x, y, m, e, vector<int>(r, -1)}; for (size_t i = 0; i < dom.size(); i++) C.gam[dom[i]] = c2[i]; cfgs.push_back(C); }
            while (next_permutation(c2.begin(), c2.end()));
        }
    long long tuples = (long long)reps.size(); for (int i = 1; i < k; i++) tuples *= P;
    fprintf(stderr, "r=%d k=%d classes=%zu perms=%lld cfgs=%zu total=%lld\n", r, k, reps.size(), P, cfgs.size(), tuples * (long long)cfgs.size());
    const int FULL = (1 << r) - 1;
    int best = -1; long long valid = 0, atbest = 0; string bestDesc;
    // precompute subset images for each permutation lazily per tuple
#pragma omp parallel
    {
        int lbest = -1; long long lvalid = 0, latbest = 0; string ldesc;
        vector<int> dist(1 << r, -1), q(1 << r);
        vector<vector<uint8_t>> img(k, vector<uint8_t>(1 << r));
        vector<uint8_t> gimg(1 << r);
#pragma omp for schedule(dynamic, 1)
        for (long long t = 0; t < tuples; t++) {
            long long tt = t;
            int idx[8];
            idx[0] = reps[tt % reps.size()]; tt /= reps.size();
            for (int i = 1; i < k; i++) { idx[i] = tt % P; tt /= P; }
            for (int i = 0; i < k; i++) {
                const vector<int>& g = perms[idx[i]];
                img[i][0] = 0;
                for (int S = 1; S <= FULL; S++) img[i][S] = img[i][S & (S - 1)] | (1 << g[__builtin_ctz(S)]);
            }
            for (const Cfg& C : cfgs) {
                // reachability from m in D
                int reach = 1 << C.m, frontier = reach;
                while (frontier) {
                    int nf = 0;
                    for (int i = 0; i < k; i++) nf |= img[i][frontier];
                    int fr = frontier & ~((1 << C.x) | (1 << C.y));
                    while (fr) { int s = __builtin_ctz(fr); fr &= fr - 1; nf |= 1 << C.gam[s]; }
                    frontier = nf & ~reach; reach |= nf;
                }
                if (reach != FULL) continue;
                lvalid++;
                // gamma image table on subsets (excluding x,y)
                int xy = (1 << C.x) | (1 << C.y);
                // BFS on hole sets
                int h = 0, tl = 0; dist[0] = 0; q[tl++] = 0;
                int T = -1;
                while (h < tl) {
                    int H = q[h++]; int d = dist[H];
                    if ((H & xy) == xy) { T = d; break; }
                    for (int i = 0; i < k; i++) { int N = img[i][H]; if (dist[N] < 0) { dist[N] = d + 1; q[tl++] = N; } }
                    int N = 1 << C.m; int fr = H & ~xy;
                    while (fr) { int s = __builtin_ctz(fr); fr &= fr - 1; N |= 1 << C.gam[s]; }
                    if (dist[N] < 0) { dist[N] = d + 1; q[tl++] = N; }
                }
                for (int j = 0; j < tl; j++) dist[q[j]] = -1;
                if (T < 0) continue;
                if (T > lbest) {
                    lbest = T; latbest = 0;
                    ostringstream os; os << "T=" << T << " gens:";
                    for (int i = 0; i < k; i++) { os << " ["; for (int s = 0; s < r; s++) os << perms[idx[i]][s] << (s + 1 < r ? "," : ""); os << "]"; }
                    os << " x=" << C.x << " y=" << C.y << " m=" << C.m << " e=" << C.e << " gamma=[";
                    for (int s = 0; s < r; s++) os << C.gam[s] << (s + 1 < r ? "," : "");
                    os << "]"; ldesc = os.str();
                }
                if (T == lbest) latbest++;
                if (T >= 2 * r) {
#pragma omp critical
                    { printf("VIOLATION T=%d r=%d\n", T, r); fflush(stdout); }
                }
            }
        }
#pragma omp critical
        { valid += lvalid; if (lbest > best) { best = lbest; atbest = 0; bestDesc = ldesc; } if (lbest == best) atbest += latbest; }
    }
    printf("rsys r=%d k=%d valid=%lld maxT=%d (2r-1=%d) count_at_max=%lld\n  %s\n", r, k, valid, best, 2 * r - 1, atbest, bestDesc.c_str());
}
