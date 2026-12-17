// Exhaustive avoiding-threshold search for small complete DFAs.
// For each automaton (letters as functions [n]->[n]) and each state q,
// thr(q) = min length of w with q not in Q.w (infinite if none).
// Letter 0 ranges over canonical representatives of functional graphs
// up to relabeling; the remaining letters range over all functions.
// Classes: ALL (q avoidable), SC (strongly connected), SCS (SC + synchronizing).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

int n, k, dumpthr = 0;

// canonical encoding of a functional graph
string enc_tree(int v, const vector<int>& f, const vector<char>& oncyc, const vector<vector<int>>& pre) {
    vector<string> ch;
    for (int u : pre[v]) if (!oncyc[u]) ch.push_back(enc_tree(u, f, oncyc, pre));
    sort(ch.begin(), ch.end());
    string s = "(";
    for (auto& c : ch) s += c;
    s += ")";
    return s;
}
string canon(const vector<int>& f) {
    int N = f.size();
    vector<vector<int>> pre(N);
    for (int i = 0; i < N; i++) pre[f[i]].push_back(i);
    vector<char> oncyc(N, 0);
    for (int i = 0; i < N; i++) { int x = f[i]; for (int m = 1; m <= N; m++) { if (x == i) { oncyc[i] = 1; break; } x = f[x]; } }
    vector<char> seen(N, 0);
    vector<string> comps;
    for (int i = 0; i < N; i++) if (oncyc[i] && !seen[i]) {
        vector<string> cyc;
        int x = i;
        do { seen[x] = 1; cyc.push_back(enc_tree(x, f, oncyc, pre)); x = f[x]; } while (x != i);
        int L = cyc.size();
        string best;
        for (int r = 0; r < L; r++) {
            string s = "[";
            for (int j = 0; j < L; j++) s += cyc[(r + j) % L] + ",";
            s += "]";
            if (r == 0 || s < best) best = s;
        }
        comps.push_back(best);
    }
    sort(comps.begin(), comps.end());
    string s;
    for (auto& c : comps) s += c + ";";
    return s;
}

static inline int IMG(int S, const vector<int>& f) { int T = 0; while (S) { T |= 1 << f[__builtin_ctz(S)]; S &= S - 1; } return T; }
struct Rec { int thr; vector<vector<int>> L; int q; };

int main(int argc, char** argv) {
    n = atoi(argv[1]);
    k = atoi(argv[2]);
    int nthreads = argc > 3 ? atoi(argv[3]) : 8;
    dumpthr = argc > 4 ? atoi(argv[4]) : 0;
    omp_set_num_threads(nthreads);
    // representatives for letter 0
    vector<vector<int>> reps;
    {
        unordered_set<string> S;
        long long tot = 1; for (int i = 0; i < n; i++) tot *= n;
        vector<int> f(n);
        for (long long c = 0; c < tot; c++) {
            long long x = c;
            for (int i = 0; i < n; i++) { f[i] = x % n; x /= n; }
            string s = canon(f);
            if (S.insert(s).second) reps.push_back(f);
        }
    }
    fprintf(stderr, "n=%d k=%d reps=%zu\n", n, k, reps.size());
    long long tot = 1; for (int i = 0; i < n * (k - 1); i++) tot *= n;
    const int FULL = (1 << n) - 1;
    // results: histograms of max threshold per class
    // class 0: ALL (per (automaton,q) pairs with finite thr), 1: SC, 2: SCS
    const int MAXT = 4096;
    vector<vector<long long>> hist(3, vector<long long>(MAXT, 0));
    vector<Rec> best(3, Rec{-1, {}, -1});
    long long cntA[3] = {0, 0, 0};
    long long R = reps.size();
#pragma omp parallel
    {
        vector<vector<long long>> lh(3, vector<long long>(MAXT, 0));
        vector<Rec> lb(3, Rec{-1, {}, -1});
        long long lc[3] = {0, 0, 0};
        vector<vector<uint16_t>> img(k, vector<uint16_t>(1 << n));
        vector<int> dist(1 << n, -1);
        vector<int> queue(1 << n);
        vector<vector<int>> L(k, vector<int>(n));
#pragma omp for schedule(dynamic, 1) collapse(2)
        for (long long r = 0; r < R; r++)
            for (long long c = 0; c < tot; c++) {
                L[0] = reps[r];
                long long x = c;
                for (int l = 1; l < k; l++)
                    for (int i = 0; i < n; i++) { L[l][i] = x % n; x /= n; }
                // BFS on images from Q with early exit once every state has a threshold
                int h = 0, t = 0;
                dist[FULL] = 0; queue[t++] = FULL;
                int thr[16];
                for (int q = 0; q < n; q++) thr[q] = -1;
                int found = 0;
                while (h < t && found < n) {
                    int S = queue[h++];
                    int d = dist[S];
                    int miss = FULL & ~S;
                    while (miss) { int q = __builtin_ctz(miss); miss &= miss - 1; if (thr[q] < 0) { thr[q] = d; found++; } }
                    if (found == n) break;
                    for (int l = 0; l < k; l++) { int T = IMG(S, L[l]); if (dist[T] < 0) { dist[T] = d + 1; queue[t++] = T; } }
                }
                for (int j = 0; j < t; j++) dist[queue[j]] = -1;
                int mx = -1, mq = -1;
                for (int q = 0; q < n; q++) if (thr[q] > mx) { mx = thr[q]; mq = q; }
                bool sc = false, syn = false;
                if (mx >= 2 * n - 4) {
                    int fw = 1, bw = 1;
                    for (int it = 0; it < n; it++) {
                        int nf = fw;
                        for (int l = 0; l < k; l++) nf |= IMG(fw, L[l]);
                        fw = nf;
                        int nb = bw;
                        for (int i = 0; i < n; i++) if (!(nb >> i & 1)) for (int l = 0; l < k; l++) if (bw >> L[l][i] & 1) { nb |= 1 << i; break; }
                        bw = nb;
                    }
                    sc = (fw == FULL) && (bw == FULL);
                    // synchronization: full BFS of images
                    h = 0; t = 0; dist[FULL] = 0; queue[t++] = FULL;
                    while (h < t) {
                        int S = queue[h++];
                        if (__builtin_popcount(S) == 1) { syn = true; break; }
                        for (int l = 0; l < k; l++) { int T = IMG(S, L[l]); if (dist[T] < 0) { dist[T] = 0; queue[t++] = T; } }
                    }
                    for (int j = 0; j < t; j++) dist[queue[j]] = -1;
                }
                int cls[3] = {1, sc ? 1 : 0, (sc && syn) ? 1 : 0};
                if (dumpthr > 0 && mx >= dumpthr) {
#pragma omp critical
                    {
                        printf("DUMP thr=%d q=%d sc=%d syn=%d", mx, mq, (int)sc, (int)syn);
                        for (auto& v : L) { printf(" ["); for (int i = 0; i < n; i++) printf("%d%s", v[i], i + 1 < n ? "," : ""); printf("]"); }
                        printf(" allthr=");
                        for (int q = 0; q < n; q++) printf("%d%s", thr[q], q + 1 < n ? "," : "");
                        printf("\n");
                    }
                }
                for (int z = 0; z < 3; z++) if (cls[z] && mx >= 0) {
                    lh[z][mx]++; lc[z]++;
                    if (mx > lb[z].thr) { lb[z].thr = mx; lb[z].L = L; lb[z].q = mq; }
                }
            }
#pragma omp critical
        {
            for (int z = 0; z < 3; z++) {
                for (int i = 0; i < MAXT; i++) hist[z][i] += lh[z][i];
                cntA[z] += lc[z];
                if (lb[z].thr > best[z].thr) best[z] = lb[z];
            }
        }
    }
    const char* names[3] = {"ALL", "SC", "SCS"};
    for (int z = 0; z < 3; z++) {
        printf("n=%d k=%d class=%s automata=%lld max_thr=%d (2n-2=%d) hist:", n, k, names[z], cntA[z], best[z].thr, 2 * n - 2);
        for (int i = 0; i < MAXT; i++) if (hist[z][i]) printf(" %d:%lld", i, hist[z][i]);
        printf("\n  example q=%d", best[z].q);
        for (auto& v : best[z].L) { printf(" ["); for (int i = 0; i < n; i++) printf("%d%s", v[i], i + 1 < n ? "," : ""); printf("]"); }
        printf("\n");
    }
}
