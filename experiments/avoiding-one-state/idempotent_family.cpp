// Idempotent sharp family: permutation generators g_1..g_k on R = {0..r-1} (q is an
// extra fixed state), c: x,y -> q, q -> y, identity elsewhere (so m = x, e = y).
// thr(q) = 1 + T, T = 2 + min_{u not in {x,y}} [ d(x,u) + d2({x,u} -> {x,y}) ],
// distances in the directed Schreier graphs on points and on unordered pairs.
// Hill-climb generators to maximize T - (2r-1); report best per r.
#include <bits/stdc++.h>
using namespace std;
int r, k;
mt19937_64 rng;

int evalT(const vector<vector<int>>& G, int x, int y) {
    // reverse BFS on pairs from target {x,y}: dist to target
    int N = r * r;
    vector<int> dp(N, -1);
    auto id = [&](int a, int b) { if (a > b) swap(a, b); return a * r + b; };
    // build inverse generators
    vector<vector<int>> inv(k, vector<int>(r));
    for (int i = 0; i < k; i++) for (int s = 0; s < r; s++) inv[i][G[i][s]] = s;
    deque<int> dq; int t0 = id(x, y); dp[t0] = 0; dq.push_back(t0);
    while (!dq.empty()) {
        int p = dq.front(); dq.pop_front(); int a = p / r, b = p % r;
        for (int i = 0; i < k; i++) { int q2 = id(inv[i][a], inv[i][b]); if (dp[q2] < 0) { dp[q2] = dp[p] + 1; dq.push_back(q2); } }
    }
    // point distances from x
    vector<int> d(r, -1); d[x] = 0; deque<int> dq2; dq2.push_back(x);
    while (!dq2.empty()) { int s = dq2.front(); dq2.pop_front(); for (int i = 0; i < k; i++) { int t = G[i][s]; if (d[t] < 0) { d[t] = d[s] + 1; dq2.push_back(t); } } }
    for (int s = 0; s < r; s++) if (d[s] < 0) return -1;  // need transitivity (R = orbit of x)
    int best = INT_MAX;
    for (int u = 0; u < r; u++) if (u != x && u != y) { int pd = dp[id(x, u)]; if (pd >= 0) best = min(best, d[u] + pd); }
    if (best == INT_MAX) return -1;
    return 2 + best;
}

int main(int argc, char** argv) {
    r = atoi(argv[1]); k = atoi(argv[2]); double secs = atof(argv[3]); rng.seed(atoi(argv[4]));
    auto t0 = chrono::steady_clock::now();
    int globalBest = -100; vector<vector<int>> GB;
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < secs) {
        vector<vector<int>> G(k, vector<int>(r));
        for (auto& g : G) { iota(g.begin(), g.end(), 0); shuffle(g.begin(), g.end(), rng); }
        int x = 0, y = 1;
        int cur = evalT(G, x, y);
        double T = 1.5;
        for (int it = 0; it < 20000; it++) {
            int i = rng() % k, a = rng() % r, b = rng() % r; if (a == b) continue;
            swap(G[i][a], G[i][b]);
            int nv = evalT(G, x, y);
            if (nv >= 0 && (nv >= cur || exp((nv - cur) / T) > (rng() % 1000000) / 1e6)) {
                cur = nv;
                if (cur - (2 * r - 1) > globalBest) { globalBest = cur - (2 * r - 1); GB = G; fprintf(stderr, "r=%d k=%d T=%d (2r-1=%d)\n", r, k, cur, 2 * r - 1); }
            } else swap(G[i][a], G[i][b]);
            T = max(0.05, T * 0.9997);
        }
    }
    printf("idem r=%d k=%d best T-(2r-1)=%d gens:", r, k, globalBest);
    for (auto& g : GB) { printf(" ["); for (int s = 0; s < r; s++) printf("%d%s", g[s], s + 1 < r ? "," : ""); printf("]"); }
    printf("\n");
}
