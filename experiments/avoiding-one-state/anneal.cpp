// Simulated annealing: maximize max_q avoiding threshold over strongly connected
// synchronizing k-letter automata on n states. Reports best found.
#include <bits/stdc++.h>
using namespace std;

int n, k;
vector<uint32_t> stamp;
vector<int> dist;
vector<uint32_t> qbuf;
uint32_t curstamp = 0;

static inline uint32_t image(uint32_t S, const vector<int>& f) {
    uint32_t T = 0;
    while (S) { int x = __builtin_ctz(S); S &= S - 1; T |= 1u << f[x]; }
    return T;
}

// returns score: max threshold over q (if SC and synchronizing), else -1
// also tie-break: sum of thresholds
pair<int,int> evaluate(const vector<vector<int>>& L, int& argq) {
    uint32_t FULL = (n == 32) ? 0xffffffffu : ((1u << n) - 1);
    // SC
    uint32_t fw = 1, bw = 1;
    for (int it = 0; it < n; it++) {
        uint32_t nf = fw;
        for (int l = 0; l < k; l++) nf |= image(fw, L[l]);
        fw = nf;
        uint32_t nb = bw;
        for (int i = 0; i < n; i++) if (!(nb >> i & 1)) for (int l = 0; l < k; l++) if (bw >> L[l][i] & 1) { nb |= 1u << i; break; }
        bw = nb;
    }
    if (fw != FULL || bw != FULL) return {-1, 0};
    curstamp++;
    size_t h = 0, t = 0;
    qbuf[t++] = FULL;
    stamp[FULL] = curstamp; dist[FULL] = 0;
    int thr[32];
    for (int q = 0; q < n; q++) thr[q] = -1;
    int found = 0;
    bool syn = false;
    while (h < t) {
        uint32_t S = qbuf[h++];
        int d = dist[S];
        if (__builtin_popcount(S) == 1) syn = true;
        uint32_t miss = FULL & ~S;
        while (miss) { int q = __builtin_ctz(miss); miss &= miss - 1; if (thr[q] < 0) { thr[q] = d; found++; } }
        if (found == n && syn) break;
        for (int l = 0; l < k; l++) {
            uint32_t T = image(S, L[l]);
            if (stamp[T] != curstamp) { stamp[T] = curstamp; dist[T] = d + 1; qbuf[t++] = T; }
        }
    }
    if (!syn) return {-1, 0};
    int mx = -1, sum = 0;
    for (int q = 0; q < n; q++) { if (thr[q] > mx) { mx = thr[q]; argq = q; } sum += max(thr[q], 0); }
    return {mx, sum};
}

int main(int argc, char** argv) {
    n = atoi(argv[1]); k = atoi(argv[2]);
    double seconds = atof(argv[3]);
    unsigned seed = argc > 4 ? atoi(argv[4]) : 1;
    mt19937_64 rng(seed);
    size_t N = 1u << n;
    stamp.assign(N, 0); dist.assign(N, 0); qbuf.assign(N, 0);
    auto t0 = chrono::steady_clock::now();
    int globalBest = -1;
    vector<vector<int>> GB; int GQ = -1;
    long long evals = 0;
    while (true) {
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (el > seconds) break;
        // random start: letter 0 a random permutation-ish, letter 1 random
        vector<vector<int>> L(k, vector<int>(n));
        for (int l = 0; l < k; l++) for (int i = 0; i < n; i++) L[l][i] = rng() % n;
        int aq;
        auto cur = evaluate(L, aq);
        double T = 2.0;
        int iters = 200000;
        for (int it = 0; it < iters; it++) {
            int l = rng() % k, i = rng() % n, old = L[l][i];
            int nv = rng() % n;
            if (nv == old) continue;
            L[l][i] = nv;
            // occasionally a second change
            int l2 = -1, i2 = -1, old2 = -1;
            if (rng() % 4 == 0) { l2 = rng() % k; i2 = rng() % n; old2 = L[l2][i2]; L[l2][i2] = rng() % n; }
            int q2;
            auto nw = evaluate(L, q2);
            evals++;
            double cs = cur.first + 0.01 * cur.second, ns = nw.first + 0.01 * nw.second;
            if (nw.first >= 0 && (ns >= cs || exp((ns - cs) / T) > (rng() % 1000000) / 1e6)) {
                cur = nw;
                if (nw.first > globalBest) {
                    globalBest = nw.first; GB = L; GQ = q2;
                    fprintf(stderr, "n=%d k=%d new best %d (2n-2=%d) at %.1fs\n", n, k, globalBest, 2 * n - 2, el);
                }
            } else {
                if (l2 >= 0) L[l2][i2] = old2;
                L[l][i] = old;
            }
            T = max(0.05, T * 0.99997);
        }
    }
    printf("n=%d k=%d best=%d (2n-2=%d) evals=%lld q=%d", n, k, globalBest, 2 * n - 2, evals, GQ);
    for (auto& v : GB) { printf(" ["); for (int i = 0; i < n; i++) printf("%d%s", v[i], i + 1 < n ? "," : ""); printf("]"); }
    printf("\n");
}
