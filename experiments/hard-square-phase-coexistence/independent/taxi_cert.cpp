// taxi_cert.cpp: independent exact spectral certificate for taxi walks at large L.
//
// --signed FILE also forbids signed corner words (see parse_signed_word) and
// adds a SIGNED report line; without it the automaton is unchanged.
//
// Build: g++ -O3 -march=native -std=c++17 -fopenmp taxi_cert.cpp -o taxi_cert
// Run:   ./taxi_cert --L 48 --signed corners.txt --lambda 949/200 --r-rule linear \
//                    --r 8259356161/10000000000 --h 90881/100000 --s 77409/50000
//        ./taxi_cert --L 44 --threshold 4:5.35
// ./taxi_cert --help lists every option.

#include <algorithm>
#include <cinttypes>
#include <chrono>
#include <cmath>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <utility>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef int64_t i64;
typedef uint64_t u64;
typedef __int128 i128;
typedef unsigned __int128 u128;

static void die(const char* fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  std::vfprintf(stderr, fmt, ap);
  va_end(ap);
  std::fputc('\n', stderr);
  std::exit(2);
}

static double now_s() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

// ---------------------------------------------------------------------------
// Exact rationals on checked __int128.
// ---------------------------------------------------------------------------
static i128 mulx(i128 a, i128 b) {
  i128 r;
  if (__builtin_mul_overflow(a, b, &r)) die("integer overflow in exact arithmetic; use smaller denominators");
  return r;
}
static i128 addx(i128 a, i128 b) {
  i128 r;
  if (__builtin_add_overflow(a, b, &r)) die("integer overflow in exact arithmetic; use smaller denominators");
  return r;
}
static i128 subx(i128 a, i128 b) {
  i128 r;
  if (__builtin_sub_overflow(a, b, &r)) die("integer overflow in exact arithmetic; use smaller denominators");
  return r;
}
static i128 absx(i128 a) { return a < 0 ? -a : a; }
static i128 gcdx(i128 a, i128 b) {
  a = absx(a);
  b = absx(b);
  while (b != 0) {
    i128 t = a % b;
    a = b;
    b = t;
  }
  return a;
}

struct Rat {
  i128 n, d;
};
static Rat mk(i128 n, i128 d) {
  if (d == 0) die("zero denominator");
  if (d < 0) {
    n = -n;
    d = -d;
  }
  i128 g = gcdx(n, d);
  if (g > 1) {
    n /= g;
    d /= g;
  }
  Rat r;
  r.n = n;
  r.d = d;
  return r;
}
static Rat radd(Rat a, Rat b) { return mk(addx(mulx(a.n, b.d), mulx(b.n, a.d)), mulx(a.d, b.d)); }
static Rat rsub(Rat a, Rat b) { return mk(subx(mulx(a.n, b.d), mulx(b.n, a.d)), mulx(a.d, b.d)); }
static Rat rmul(Rat a, Rat b) { return mk(mulx(a.n, b.n), mulx(a.d, b.d)); }
static Rat rdiv(Rat a, Rat b) { return mk(mulx(a.n, b.d), mulx(a.d, b.n)); }
static int rsign(Rat a) { return a.n < 0 ? -1 : (a.n > 0 ? 1 : 0); }
static double rval(Rat a) { return (double)a.n / (double)a.d; }

static std::string i128str(i128 v) {
  if (v == 0) return "0";
  bool neg = v < 0;
  u128 u = neg ? (u128)(-(v + 1)) + 1 : (u128)v;
  std::string s;
  while (u != 0) {
    s.push_back((char)('0' + (int)(u % 10)));
    u /= 10;
  }
  if (neg) s.push_back('-');
  std::reverse(s.begin(), s.end());
  return s;
}
static std::string rstr(Rat a) { return i128str(a.n) + "/" + i128str(a.d); }

static i128 parse_digits(const std::string& s, const std::string& whole) {
  if (s.empty()) die("cannot parse number '%s'", whole.c_str());
  i128 v = 0;
  for (char ch : s) {
    if (ch < '0' || ch > '9') die("cannot parse number '%s'", whole.c_str());
    v = addx(mulx(v, 10), ch - '0');
  }
  return v;
}

// Accepts "a", "a/b", "a.bcd" with an optional sign.
static Rat parse_rat(const std::string& in) {
  std::string s = in;
  bool neg = false;
  if (!s.empty() && (s[0] == '-' || s[0] == '+')) {
    neg = s[0] == '-';
    s = s.substr(1);
  }
  Rat r;
  size_t slash = s.find('/');
  size_t dot = s.find('.');
  if (slash != std::string::npos) {
    r = mk(parse_digits(s.substr(0, slash), in), parse_digits(s.substr(slash + 1), in));
  } else if (dot != std::string::npos) {
    std::string ip = s.substr(0, dot), fp = s.substr(dot + 1);
    if (ip.empty()) ip = "0";
    i128 d = 1;
    for (size_t i = 0; i < fp.size(); ++i) d = mulx(d, 10);
    i128 n = addx(mulx(parse_digits(ip, in), d), fp.empty() ? 0 : parse_digits(fp, in));
    r = mk(n, d);
  } else {
    r = mk(parse_digits(s, in), 1);
  }
  if (neg) r.n = -r.n;
  return r;
}

// Smallest k/den with (k/den)^2 >= q (q >= 0).
static Rat ceil_rat_sqrt(Rat q, i64 den) {
  i128 D = den;
  i128 k = (i128)std::floor(std::sqrt(rval(q)) * (double)den) - 2;
  if (k < 0) k = 0;
  while (mulx(mulx(k, k), q.d) < mulx(q.n, mulx(D, D))) k += 1;
  return mk(k, D);
}

// ---------------------------------------------------------------------------
// Modes.
// ---------------------------------------------------------------------------
static const int FRESH = 0;
static const int NMODE = 21;
static const int SCALE_BITS = 52;

struct ModeTr {
  int cnt;
  uint8_t mode[2];
  uint8_t w[2];
};
static ModeTr MT[NMODE][2];

// Trie output bits. A loop or TT forbids its last letter whatever the turn
// senses. A signed word fixes every turn sense once its last turn's sense is
// known (gap parity), so it forbids the step only when the target mode's sense,
// which is the sense of the path's most recent turn, equals that last sense.
static const uint8_t OUT_ANY = 1;
static const uint8_t OUT_SENSE0 = 2;  // signed word whose last turn has sense 0
static const uint8_t OUT_SENSE1 = 4;  // signed word whose last turn has sense 1
// Output bits that forbid entering mode m. FRESH has no turn yet, so no signed
// word (which holds at least one turn) can end in it.
static uint8_t BLOCK[NMODE];

// Turn senses. Only a concave turn may carry a charge (weight h or r); a convex
// turn always costs 1. check_signed_semantics verifies this against MT.
static const int CONCAVE = 1;
static const int CONVEX = 0;

static uint8_t out_sense(int sense) { return sense ? OUT_SENSE1 : OUT_SENSE0; }
static int enc(int sense, int flag, int d) { return 1 + ((sense << 1) | flag) * 5 + d; }
static int mode_sense(int m) { return ((m - 1) / 5) >> 1; }  // m != FRESH

static void build_mode_table() {
  for (int m = 0; m < NMODE; ++m) {
    BLOCK[m] = m == FRESH ? OUT_ANY : (uint8_t)(OUT_ANY | out_sense(mode_sense(m)));
    for (int c = 0; c < 2; ++c) {
      ModeTr t = {0, {0, 0}, {0, 0}};
      if (m == FRESH) {
        if (c == 0) {
          t.mode[0] = FRESH;
          t.w[0] = 0;
          t.cnt = 1;
        } else {
          t.mode[0] = (uint8_t)enc(0, 1, 0);
          t.w[0] = 0;
          t.mode[1] = (uint8_t)enc(1, 1, 0);
          t.w[1] = 0;
          t.cnt = 2;
        }
      } else {
        int k = m - 1;
        int sense = (k / 5) >> 1, flag = (k / 5) & 1, d = k % 5;
        if (c == 0) {
          t.mode[0] = (uint8_t)enc(sense, flag, d < 4 ? d + 1 : 3);
          t.w[0] = 0;
          t.cnt = 1;
        } else if (d != 0) {
          int w = 0;  // charge of the remembered turn, settled now that its next gap is known
          if (sense == CONCAVE) {
            if (d == 2)
              w = 0;
            else if (d == 1 && flag)
              w = 1;
            else
              w = 2;
          }
          bool gap_odd = (d == 2 || d == 4);
          int nsense = gap_odd ? sense : 1 - sense;
          t.mode[0] = (uint8_t)enc(nsense, d == 1 ? 1 : 0, 0);
          t.w[0] = (uint8_t)w;
          t.cnt = 1;
        }
      }
      MT[m][c] = t;
    }
  }
}

// ---------------------------------------------------------------------------
// Taxi polygons.
// ---------------------------------------------------------------------------
struct PolyEnum {
  int L = 0, OFF = 0, W = 0;
  std::vector<uint8_t> vis;
  std::vector<std::pair<int, u64>> pats;

  void dfs(int x, int y, int axis, int n, int k, u64 bits, bool last_t) {
    for (int c = 0; c < 2; ++c) {
      if (c && last_t) continue;
      int a2 = axis ^ c;
      int nx = x, ny = y;
      if (a2 == 0)
        nx += (y & 1) ? -1 : 1;
      else
        ny += (x & 1) ? -1 : 1;
      u64 nb = bits | ((u64)c << k);
      if (nx == 0 && ny == 0) {
        pats.push_back(std::make_pair(k + 1, nb));
        continue;
      }
      if (std::abs(nx) + std::abs(ny) > L - (n + 1)) continue;
      size_t cell = (size_t)(nx + OFF) * (size_t)W + (size_t)(ny + OFF);
      if (vis[cell]) continue;
      vis[cell] = 1;
      dfs(nx, ny, a2, n + 1, k + 1, nb, c == 1);
      vis[cell] = 0;
    }
  }

  void run(int L_) {
    L = L_;
    OFF = L + 2;
    W = 2 * L + 5;
    vis.assign((size_t)W * (size_t)W, 0);
    pats.clear();
    if (L >= 2) {
      vis[(size_t)(1 + OFF) * (size_t)W + (size_t)OFF] = 1;
      dfs(1, 0, 0, 1, 0, 0, false);
    }
  }
};

// ---------------------------------------------------------------------------
// Aho-Corasick automaton.
// ---------------------------------------------------------------------------
struct AC {
  std::vector<int32_t> go0, go1;
  std::vector<uint8_t> term;  // OUT_* bits of every word ending here (suffixes included after finish)

  AC() {
    go0.push_back(-1);
    go1.push_back(-1);
    term.push_back(0);
  }
  int32_t& go(int c, int32_t u) { return c ? go1[u] : go0[u]; }
  int32_t go_c(int c, int32_t u) const { return c ? go1[u] : go0[u]; }

  void insert(int k, u64 bits, uint8_t out) {
    int32_t u = 0;
    for (int i = 0; i < k; ++i) {
      int c = (int)((bits >> i) & 1);
      int32_t v = go(c, u);
      if (v < 0) {
        if (term.size() >= (size_t)INT32_MAX) die("trie too large for int32 node ids");
        v = (int32_t)term.size();
        go0.push_back(-1);
        go1.push_back(-1);
        term.push_back(0);
        go(c, u) = v;
      }
      u = v;
    }
    term[u] |= out;
  }

  void finish() {
    size_t n = term.size();
    std::vector<int32_t> fail(n, 0), queue;
    queue.reserve(n);
    for (int c = 0; c < 2; ++c) {
      int32_t v = go(c, 0);
      if (v < 0) {
        go(c, 0) = 0;
      } else {
        fail[v] = 0;
        queue.push_back(v);
      }
    }
    for (size_t h = 0; h < queue.size(); ++h) {
      int32_t u = queue[h];
      int32_t fu = fail[u];
      term[u] |= term[fu];  // BFS order: term[fu] already holds its own suffix outputs
      for (int c = 0; c < 2; ++c) {
        int32_t v = go(c, u);
        if (v < 0) {
          go(c, u) = go(c, fu);
        } else {
          fail[v] = go(c, fu);
          queue.push_back(v);
        }
      }
    }
  }
};

// ---------------------------------------------------------------------------
// Product automaton.
// ---------------------------------------------------------------------------
struct Product {
  const AC* ac = nullptr;
  std::vector<uint32_t> mask;
  std::vector<u64> base;
  std::vector<uint32_t> node_of;
  std::vector<uint8_t> mode_of;
  u64 nstates = 0, nedges = 0;

  inline u64 id(int32_t node, int mode) const {
    return base[node] + (u64)__builtin_popcount(mask[node] & ((1u << mode) - 1u));
  }

  inline int succ(u64 s, uint32_t* tgt, uint8_t* w) const {
    int32_t u = (int32_t)node_of[s];
    int m = mode_of[s];
    int cnt = 0;
    for (int c = 0; c < 2; ++c) {
      int32_t v = ac->go_c(c, u);
      uint8_t out = ac->term[v];
      const ModeTr& t = MT[m][c];
      for (int j = 0; j < t.cnt; ++j) {
        int nm = t.mode[j];
        if (out & BLOCK[nm]) continue;  // same test as build()
        tgt[cnt] = (uint32_t)id(v, nm);
        w[cnt] = t.w[j];
        ++cnt;
      }
    }
    return cnt;
  }

  void build(const AC& a) {
    ac = &a;
    size_t nodes = a.term.size();
    mask.assign(nodes, 0);
    std::vector<u64> work;
    work.push_back((u64)0 * NMODE + FRESH);
    mask[0] |= 1u << FRESH;
    nedges = 0;
    for (size_t h = 0; h < work.size(); ++h) {
      u64 key = work[h];
      int32_t u = (int32_t)(key / NMODE);
      int m = (int)(key % NMODE);
      for (int c = 0; c < 2; ++c) {
        int32_t v = a.go_c(c, u);
        uint8_t out = a.term[v];
        const ModeTr& t = MT[m][c];
        for (int j = 0; j < t.cnt; ++j) {
          int nm = t.mode[j];
          if (out & BLOCK[nm]) continue;  // same test as succ()
          ++nedges;
          if (!((mask[v] >> nm) & 1u)) {
            mask[v] |= 1u << nm;
            work.push_back((u64)v * NMODE + (u64)nm);
          }
        }
      }
    }
    nstates = work.size();
    if (nstates >= (u64)UINT32_MAX) die("too many states for uint32 ids");
    std::vector<u64>().swap(work);
    base.assign(nodes + 1, 0);
    for (size_t i = 0; i < nodes; ++i) base[i + 1] = base[i] + (u64)__builtin_popcount(mask[i]);
    node_of.assign(nstates, 0);
    mode_of.assign(nstates, 0);
    for (size_t i = 0; i < nodes; ++i) {
      u64 b = base[i];
      for (int m = 0; m < NMODE; ++m) {
        if ((mask[i] >> m) & 1u) {
          node_of[b] = (uint32_t)i;
          mode_of[b] = (uint8_t)m;
          ++b;
        }
      }
    }
  }
};

// ---------------------------------------------------------------------------
// Strongly connected components and per-SCC CSR.
// ---------------------------------------------------------------------------
struct SCC {
  u64 id = 0;
  u64 n = 0;
  std::vector<u64> off;      // row offsets (n + 1)
  std::vector<uint32_t> ed;  // local targets
  std::vector<uint8_t> ew;   // weight classes
  std::vector<double> warm;  // warm start for scans
};

static void tarjan(const Product& P, std::vector<uint32_t>& comp, u64& ncomp) {
  const uint32_t NONE = UINT32_MAX;
  u64 S = P.nstates;
  std::vector<uint32_t> idx(S, NONE), low(S, 0);
  comp.assign(S, NONE);
  std::vector<uint32_t> stk;
  std::vector<std::pair<uint32_t, uint8_t>> call;
  uint32_t counter = 0;
  ncomp = 0;
  uint32_t tg[3];
  uint8_t ww[3];
  for (u64 s0 = 0; s0 < S; ++s0) {
    if (idx[s0] != NONE) continue;
    idx[s0] = low[s0] = counter++;
    stk.push_back((uint32_t)s0);
    call.push_back(std::make_pair((uint32_t)s0, (uint8_t)0));
    while (!call.empty()) {
      uint32_t v = call.back().first;
      int it = call.back().second;
      int nt = P.succ(v, tg, ww);
      if (it < nt) {
        call.back().second = (uint8_t)(it + 1);
        uint32_t w = tg[it];
        if (idx[w] == NONE) {
          idx[w] = low[w] = counter++;
          stk.push_back(w);
          call.push_back(std::make_pair(w, (uint8_t)0));
        } else if (comp[w] == NONE) {
          if (idx[w] < low[v]) low[v] = idx[w];
        }
      } else {
        call.pop_back();
        if (low[v] == idx[v]) {
          while (true) {
            uint32_t w = stk.back();
            stk.pop_back();
            comp[w] = (uint32_t)ncomp;
            if (w == v) break;
          }
          ++ncomp;
        }
        if (!call.empty()) {
          uint32_t p = call.back().first;
          if (low[v] < low[p]) low[p] = low[v];
        }
      }
    }
  }
}

static std::vector<SCC> build_sccs(const Product& P, const std::vector<uint32_t>& comp, u64 ncomp) {
  u64 S = P.nstates;
  uint32_t tg[3];
  uint8_t ww[3];
  std::vector<u64> size(ncomp, 0);
  std::vector<uint8_t> has_edge(ncomp, 0);
  for (u64 s = 0; s < S; ++s) {
    ++size[comp[s]];
    int nt = P.succ(s, tg, ww);
    for (int j = 0; j < nt; ++j)
      if (comp[tg[j]] == comp[s]) has_edge[comp[s]] = 1;
  }
  std::vector<u64> rank(ncomp, UINT64_MAX);
  std::vector<SCC> out;
  for (u64 c = 0; c < ncomp; ++c) {
    if (has_edge[c]) {
      rank[c] = out.size();
      SCC x;
      x.id = c;
      x.n = size[c];
      out.push_back(x);
    }
  }
  // local index = order of global id inside the component
  std::vector<uint32_t> loc(S, 0);
  std::vector<u64> fill(out.size(), 0);
  for (u64 s = 0; s < S; ++s) {
    u64 r = rank[comp[s]];
    if (r == UINT64_MAX) continue;
    loc[s] = (uint32_t)fill[r]++;
  }
  for (auto& x : out) {
    x.off.assign(x.n + 1, 0);
  }
  for (u64 s = 0; s < S; ++s) {
    u64 r = rank[comp[s]];
    if (r == UINT64_MAX) continue;
    int nt = P.succ(s, tg, ww);
    u64 k = 0;
    for (int j = 0; j < nt; ++j)
      if (comp[tg[j]] == comp[s]) ++k;
    out[r].off[loc[s] + 1] = k;
  }
  for (auto& x : out) {
    for (u64 i = 0; i < x.n; ++i) x.off[i + 1] += x.off[i];
    x.ed.assign(x.off[x.n], 0);
    x.ew.assign(x.off[x.n], 0);
  }
  for (u64 s = 0; s < S; ++s) {
    u64 r = rank[comp[s]];
    if (r == UINT64_MAX) continue;
    int nt = P.succ(s, tg, ww);
    u64 p = out[r].off[loc[s]];
    for (int j = 0; j < nt; ++j) {
      if (comp[tg[j]] != comp[s]) continue;
      out[r].ed[p] = loc[tg[j]];
      out[r].ew[p] = ww[j];
      ++p;
    }
  }
  std::stable_sort(out.begin(), out.end(), [](const SCC& a, const SCC& b) { return a.n > b.n; });
  return out;
}

// ---------------------------------------------------------------------------
// Power iteration and exact certificate.
// ---------------------------------------------------------------------------
struct Bounds {
  double lo, hi;
  std::vector<double> x;
};

static Bounds power_bounds(const SCC& c, const double wv[3], int iters, double tol, const std::vector<double>* x0) {
  i64 n = (i64)c.n;
  std::vector<double> x(n, 1.0), y(n, 0.0);
  if (x0 && (i64)x0->size() == n) x = *x0;
  Bounds b;
  b.lo = 0.0;
  b.hi = INFINITY;
  b.x = x;
  for (int it = 0; it < iters; ++it) {
    double lo = INFINITY, hi = 0.0, ymax = 0.0;
#pragma omp parallel for schedule(static) reduction(min : lo) reduction(max : hi) reduction(max : ymax)
    for (i64 i = 0; i < n; ++i) {
      double acc = 0.0;
      for (u64 e = c.off[i]; e < c.off[i + 1]; ++e) acc += wv[c.ew[e]] * x[c.ed[e]];
      y[i] = acc;
      double r = acc / x[i];
      if (r < lo) lo = r;
      if (r > hi) hi = r;
      if (acc > ymax) ymax = acc;
    }
    if (lo > b.lo) b.lo = lo;
    if (hi < b.hi) {
      b.hi = hi;
      b.x = x;
    }
    if (hi - lo <= tol * hi) break;
#pragma omp parallel for schedule(static)
    for (i64 i = 0; i < n; ++i) x[i] = y[i] / ymax;
  }
  return b;
}

struct CertResult {
  u64 violations;
  i128 min_abs;
  double min_rel;
};

static CertResult exact_check(const SCC& c, const std::vector<double>& x, const i128 W[3], i128 sn, i128 sd,
                              i128 D) {
  i64 n = (i64)c.n;
  double xm = 0.0;
  for (i64 i = 0; i < n; ++i) xm = std::max(xm, x[i]);
  const double scale = std::ldexp(1.0, SCALE_BITS);
  std::vector<u64> v(n);
#pragma omp parallel for schedule(static)
  for (i64 i = 0; i < n; ++i) {
    // Any positive integer v is a valid witness, so a NaN or out-of-range float
    // only maps to 1 (never to an undefined conversion); the exact rows decide.
    double t = std::ceil(x[i] / xm * scale);
    v[i] = (t >= 1.0 && t <= scale) ? (u64)t : 1;
  }
  CertResult res;
  res.violations = 0;
  res.min_abs = 0;
  res.min_rel = INFINITY;
  bool have = false;
#pragma omp parallel
  {
    u64 viol = 0;
    i128 mabs = 0;
    bool h = false;
    double mrel = INFINITY;
#pragma omp for schedule(static)
    for (i64 i = 0; i < n; ++i) {
      i128 lhs = 0;
      for (u64 e = c.off[i]; e < c.off[i + 1]; ++e) lhs = addx(lhs, mulx(W[c.ew[e]], (i128)v[c.ed[e]]));
      i128 left = mulx(sd, lhs);
      i128 right = mulx(mulx(sn, D), (i128)v[i]);
      i128 gap = subx(right, left);
      if (gap <= 0) ++viol;
      if (!h || gap < mabs) {
        mabs = gap;
        h = true;
      }
      double rel = (double)gap / (double)right;
      if (rel < mrel) mrel = rel;
    }
#pragma omp critical
    {
      res.violations += viol;
      if (h && (!have || mabs < res.min_abs)) {
        res.min_abs = mabs;
        have = true;
      }
      if (mrel < res.min_rel) res.min_rel = mrel;
    }
  }
  return res;
}

// ---------------------------------------------------------------------------
// Command line.
// ---------------------------------------------------------------------------
struct Args {
  int L = -1;
  std::string lam, lambda_range, marks = "baseline", r_rule = "sqrt", r, h, s, scan, threshold, signed_path;
  i64 den = 1000000;
  int iters = 20000;
  double tol = 1e-12;
  int count = 0;
  bool patterns_only = false;
};

static void usage() {
  std::printf(
      "usage: taxi_cert --L INT [--lambda Q | --lambda-range Q:Q] [--marks baseline|constant]\n"
      "                 [--r-rule sqrt|linear]\n"
      "                 [--r Q] [--h Q] [--s Q] [--den INT] [--iters INT] [--tol X]\n"
      "                 [--count M] [--scan lo:hi:k] [--threshold lo:hi] [--patterns-only]\n"
      "                 [--signed FILE]\n"
      "Q is a rational: 5, 24/5 or 5.35.\n"
      "--signed FILE forbids signed words, one per line over 0=straight, 1=concave, 2=convex.\n");
}

static Args parse_args(int argc, char** argv) {
  Args a;
  for (int i = 1; i < argc; ++i) {
    std::string k = argv[i];
    auto val = [&](void) -> std::string {
      if (i + 1 >= argc) die("missing value for %s", k.c_str());
      return std::string(argv[++i]);
    };
    if (k == "--L")
      a.L = std::atoi(val().c_str());
    else if (k == "--lambda")
      a.lam = val();
    else if (k == "--lambda-range")
      a.lambda_range = val();
    else if (k == "--marks")
      a.marks = val();
    else if (k == "--r-rule")
      a.r_rule = val();
    else if (k == "--r")
      a.r = val();
    else if (k == "--h")
      a.h = val();
    else if (k == "--s")
      a.s = val();
    else if (k == "--den")
      a.den = std::atoll(val().c_str());
    else if (k == "--iters")
      a.iters = std::atoi(val().c_str());
    else if (k == "--tol")
      a.tol = std::atof(val().c_str());
    else if (k == "--count")
      a.count = std::atoi(val().c_str());
    else if (k == "--scan")
      a.scan = val();
    else if (k == "--threshold")
      a.threshold = val();
    else if (k == "--patterns-only")
      a.patterns_only = true;
    else if (k == "--signed")
      a.signed_path = val();
    else if (k == "--help" || k == "-h") {
      usage();
      std::exit(0);
    } else
      die("unknown option %s", k.c_str());
  }
  if (a.L < 2 || a.L > 60) die("--L must be in [2, 60]");
  if (a.marks != "baseline" && a.marks != "constant") die("--marks must be baseline or constant");
  if (a.r_rule != "sqrt" && a.r_rule != "linear") die("--r-rule must be sqrt or linear");
  if (a.den < 1) die("--den must be positive");
  return a;
}

static std::vector<std::string> split(const std::string& s, char sep) {
  std::vector<std::string> out;
  size_t p = 0;
  while (true) {
    size_t q = s.find(sep, p);
    out.push_back(s.substr(p, q == std::string::npos ? std::string::npos : q - p));
    if (q == std::string::npos) break;
    p = q + 1;
  }
  return out;
}

// One signed forbidden word: letters as in the trie (bit i = 1 for a turn) and
// the mode sense of its last turn.
struct SignedWord {
  int k;
  u64 bits;
  int sense;
};

// Parses one word over {0,1,2}: 0 = straight, 1 = concave turn, 2 = convex
// turn. The word must hold a turn, keep turns at least 2 apart (no TT) and
// follow gap parity: an odd gap keeps the sense, an even gap flips it.
// Returns "" on success, else the reason.
static std::string parse_signed_word(const std::string& s, SignedWord& w) {
  if (s.size() > 64) return "word longer than 64 letters";
  w.k = (int)s.size();
  w.bits = 0;
  w.sense = -1;
  int last = -1;
  for (int i = 0; i < w.k; ++i) {
    if (s[i] == '0') continue;
    if (s[i] != '1' && s[i] != '2') return "letter " + std::to_string(i) + " is not 0, 1 or 2";
    int sense = s[i] == '1' ? CONCAVE : CONVEX;
    if (last >= 0) {
      int gap = i - last;
      if (gap < 2) return "turns at " + std::to_string(last) + " and " + std::to_string(i) + " are adjacent (TT)";
      if (sense != ((gap & 1) ? w.sense : 1 - w.sense))
        return "turn at " + std::to_string(i) + " breaks gap parity after gap " + std::to_string(gap);
    }
    w.bits |= (u64)1 << i;
    w.sense = sense;
    last = i;
  }
  if (last < 0) return "word has no turn";
  return "";
}

// Exact startup check tying both digits to the weight table, run on every
// start. A word "1" must forbid modes whose remembered turn gets a charge
// (w != 0) on some step; a word "2" must forbid only modes whose remembered
// turn never does. The parser's gap parity must match the mode table, and TT or
// a word without a turn must be rejected.
static void check_signed_semantics() {
  SignedWord w;
  int modes[2] = {0, 0}, charged[2] = {0, 0};
  const char* digit[2] = {"1", "2"};
  for (int i = 0; i < 2; ++i) {
    if (!parse_signed_word(digit[i], w).empty()) die("self-check: cannot parse word %s", digit[i]);
    for (int m = 0; m < NMODE; ++m) {
      if (!(BLOCK[m] & out_sense(w.sense))) continue;
      ++modes[i];
      for (int c = 0; c < 2; ++c)
        for (int j = 0; j < MT[m][c].cnt; ++j) charged[i] += MT[m][c].w[j] != 0;
    }
  }
  if (modes[0] == 0 || charged[0] == 0) die("self-check: digit 1 (concave) never reaches a charged turn");
  if (modes[1] == 0 || charged[1] != 0) die("self-check: digit 2 (convex) reaches a charged turn");
  for (int gap = 2; gap <= 7; ++gap) {
    int m = enc(CONCAVE, 0, 0);
    for (int i = 1; i < gap; ++i) m = MT[m][0].mode[0];
    if (MT[m][1].cnt != 1) die("self-check: no turn step after gap %d", gap);
    int target = mode_sense(MT[m][1].mode[0]);
    std::string body = "1" + std::string(gap - 1, '0');
    int accepted = 0;
    for (int i = 0; i < 2; ++i) {
      if (!parse_signed_word(body + digit[i], w).empty()) continue;
      ++accepted;
      if (w.sense != target) die("self-check: parser sense disagrees with the mode table at gap %d", gap);
    }
    if (accepted != 1) die("self-check: parser accepts %d of 2 signs at gap %d", accepted, gap);
  }
  if (parse_signed_word("11", w).empty() || parse_signed_word("000", w).empty())
    die("self-check: parser accepts TT or a word without a turn");
}

static std::vector<SignedWord> read_signed(const std::string& path) {
  std::ifstream in(path);
  if (!in) die("cannot open --signed file %s", path.c_str());
  std::vector<SignedWord> out;
  std::string line;
  for (size_t ln = 1; std::getline(in, line); ++ln) {
    if (!line.empty() && line.back() == '\r') line.pop_back();
    if (line.empty()) continue;
    SignedWord w;
    std::string err = parse_signed_word(line, w);
    if (!err.empty()) die("%s:%zu: %s", path.c_str(), ln, err.c_str());
    out.push_back(w);
  }
  if (in.bad()) die("read error in --signed file %s", path.c_str());
  if (out.empty()) die("--signed file %s holds no words", path.c_str());
  return out;
}

static void float_rho(std::vector<SCC>& sccs, const Args& a, double lam, double& lo_all, double& hi_all) {
  double r = 1.0, h = 1.0;
  if (a.marks == "baseline") {
    r = a.r_rule == "linear" ? lam / (1 + lam) : std::sqrt(lam / (1 + lam));
    h = std::sqrt(r);
  }
  double wv[3] = {1.0, h, r};
  lo_all = 0.0;
  hi_all = 0.0;
  for (auto& c : sccs) {
    Bounds b = power_bounds(c, wv, a.iters, a.tol, c.warm.empty() ? nullptr : &c.warm);
    c.warm = b.x;
    lo_all = std::max(lo_all, b.lo);
    hi_all = std::max(hi_all, b.hi);
  }
}

static void run_counts(const Product& P, int M) {
  int pa = M / 2 + 2;
  u64 S = P.nstates;
  u64 cells = S * (u64)pa * (u64)pa;
  if (cells > 400000000ULL) die("--count needs %llu cells; use a smaller L or M", (unsigned long long)cells);
  std::vector<u64> cur(cells, 0), nxt(cells, 0);
  u64 start = P.id(0, FRESH);
  cur[start * pa * pa] = 1;
  uint32_t tg[3];
  uint8_t ww[3];
  for (int m = 0; m <= M; ++m) {
    std::vector<u64> tot((size_t)pa * pa, 0);
    for (u64 s = 0; s < S; ++s)
      for (int t = 0; t < pa * pa; ++t) tot[t] += cur[s * pa * pa + t];
    for (int a = 0; a < pa; ++a)
      for (int b = 0; b < pa; ++b)
        if (tot[(size_t)a * pa + b])
          std::printf("COUNT %d %d %d %llu\n", m, a, b, (unsigned long long)tot[(size_t)a * pa + b]);
    if (m == M) break;
    std::fill(nxt.begin(), nxt.end(), 0);
    for (u64 s = 0; s < S; ++s) {
      const u64* cs = &cur[s * pa * pa];
      bool any = false;
      for (int t = 0; t < pa * pa; ++t)
        if (cs[t]) {
          any = true;
          break;
        }
      if (!any) continue;
      for (int a = 0; a < pa; ++a)
        if (cs[(size_t)(pa - 1) * pa + a] || cs[(size_t)a * pa + pa - 1]) die("count polynomial overflowed its buffer");
      int nt = P.succ(s, tg, ww);
      for (int j = 0; j < nt; ++j) {
        u64* ns = &nxt[(u64)tg[j] * pa * pa];
        int da = ww[j] == 2 ? 1 : 0, db = ww[j] == 1 ? 1 : 0;
        for (int a = 0; a + da < pa; ++a)
          for (int b = 0; b + db < pa; ++b) ns[(size_t)(a + da) * pa + (b + db)] += cs[(size_t)a * pa + b];
      }
    }
    std::swap(cur, nxt);
  }
}

int main(int argc, char** argv) {
  Args a = parse_args(argc, argv);
  build_mode_table();
  check_signed_semantics();
  std::setvbuf(stdout, nullptr, _IOLBF, 0);

  std::vector<SignedWord> signed_words;
  if (!a.signed_path.empty()) {
    signed_words = read_signed(a.signed_path);
    size_t concave = 0;
    for (auto& w : signed_words) concave += w.sense == CONCAVE;
    std::printf("SIGNED words=%zu last_concave=%zu last_convex=%zu\n", signed_words.size(), concave,
                signed_words.size() - concave);
  }

  double t0 = now_s();
  PolyEnum pe;
  pe.run(a.L);
  std::vector<u64> bylen(a.L + 2, 0);
  for (auto& p : pe.pats) ++bylen[p.first + 1];
  std::printf("PATTERNS L=%d total=%zu time=%.2fs\n", a.L, pe.pats.size(), now_s() - t0);
  for (int n = 0; n <= a.L + 1; ++n)
    if (bylen[n]) std::printf("PATLEN %d %llu\n", n, (unsigned long long)bylen[n]);

  t0 = now_s();
  AC ac;
  for (auto& p : pe.pats) ac.insert(p.first, p.second, OUT_ANY);
  ac.insert(2, 3, OUT_ANY);  // TT
  for (auto& w : signed_words) ac.insert(w.k, w.bits, out_sense(w.sense));
  std::vector<std::pair<int, u64>>().swap(pe.pats);
  ac.finish();
  std::printf("TRIE nodes=%zu time=%.2fs\n", ac.term.size(), now_s() - t0);

  t0 = now_s();
  Product P;
  P.build(ac);
  std::printf("STATES total=%llu edges=%llu time=%.2fs\n", (unsigned long long)P.nstates,
              (unsigned long long)P.nedges, now_s() - t0);

  t0 = now_s();
  std::vector<uint32_t> comp;
  u64 ncomp = 0;
  tarjan(P, comp, ncomp);
  std::vector<SCC> sccs = build_sccs(P, comp, ncomp);
  std::vector<uint32_t>().swap(comp);
  std::printf("SCC total=%llu nontrivial=%zu largest=%llu time=%.2fs\n", (unsigned long long)ncomp, sccs.size(),
              (unsigned long long)(sccs.empty() ? 0 : sccs[0].n), now_s() - t0);
  if (a.patterns_only) return 0;

  if (a.count > 0) run_counts(P, a.count);

  if (!a.scan.empty()) {
    std::vector<std::string> f = split(a.scan, ':');
    if (f.size() != 3) die("--scan wants lo:hi:k");
    double lo = rval(parse_rat(f[0])), hi = rval(parse_rat(f[1]));
    int k = std::atoi(f[2].c_str());
    for (int i = 0; i <= k; ++i) {
      double lam = lo + (hi - lo) * i / std::max(k, 1);
      double rl, rh;
      float_rho(sccs, a, lam, rl, rh);
      double q = std::pow(1 + lam, 0.25);
      std::printf("SCAN lambda=%.6f rho_lo=%.10f rho_hi=%.10f quartic_root=%.10f ok=%s\n", lam, rl, rh, q,
                  rh < q ? "True" : "False");
    }
  }

  if (!a.threshold.empty()) {
    std::vector<std::string> f = split(a.threshold, ':');
    if (f.size() != 2) die("--threshold wants lo:hi");
    double lo = rval(parse_rat(f[0])), hi = rval(parse_rat(f[1]));
    auto fn = [&](double lam) {
      double rl, rh;
      float_rho(sccs, a, lam, rl, rh);
      return rh - std::pow(1 + lam, 0.25);
    };
    double flo = fn(lo), fhi = fn(hi);
    if (flo * fhi > 0) {
      std::printf("THRESHOLD no sign change on [%g, %g]: f(lo)=%.3e f(hi)=%.3e\n", lo, hi, flo, fhi);
    } else {
      for (int it = 0; it < 40; ++it) {
        double mid = 0.5 * (lo + hi);
        double fm = fn(mid);
        if ((fm > 0) == (flo > 0)) {
          lo = mid;
          flo = fm;
        } else {
          hi = mid;
          fhi = fm;
        }
      }
      std::printf("THRESHOLD lambda* in [%.9f, %.9f] (floating, rho upper bound)\n", lo, hi);
    }
  }

  if (a.lam.empty() && a.lambda_range.empty()) return 0;

  // ---- certification ----
  Rat lam_lo, lam_hi;
  if (!a.lambda_range.empty()) {
    std::vector<std::string> f = split(a.lambda_range, ':');
    if (f.size() != 2) die("--lambda-range wants lo:hi");
    lam_lo = parse_rat(f[0]);
    lam_hi = parse_rat(f[1]);
  } else {
    lam_lo = lam_hi = parse_rat(a.lam);
  }
  if (rsign(rsub(lam_hi, lam_lo)) < 0 || rsign(lam_lo) <= 0) die("bad lambda range");
  Rat one = mk(1, 1);
  Rat rmin = rdiv(lam_hi, radd(one, lam_hi));
  bool linear = a.r_rule == "linear";
  Rat r;
  if (!a.r.empty())
    r = parse_rat(a.r);
  else if (linear)
    r = mk(addx(mulx(rmin.n, a.den), rmin.d - 1) / rmin.d, a.den);  // ceil(rmin * den) / den
  else
    r = ceil_rat_sqrt(rmin, a.den);
  Rat h = a.h.empty() ? ceil_rat_sqrt(r, a.den) : parse_rat(a.h);
  Rat r_eff = r, h_eff = h;
  bool ok_params = true;
  if (a.marks == "baseline") {
    Rat r2m = linear ? rsub(r, rmin) : rsub(rmul(r, r), rmin);
    Rat h2m = rsub(rmul(h, h), r);
    std::printf("PARAM lambda_lo=%s lambda_hi=%s r=%s h=%s marks=baseline\n", rstr(lam_lo).c_str(),
                rstr(lam_hi).c_str(), rstr(r).c_str(), rstr(h).c_str());
    std::printf("CHECK %s>=lam/(1+lam) %s margin=%s (~%.3e)\n", linear ? "r" : "r^2", rsign(r2m) >= 0 ? "ok" : "FAIL",
                rstr(r2m).c_str(), rval(r2m));
    std::printf("CHECK h^2>=r %s margin=%s (~%.3e)\n", rsign(h2m) >= 0 ? "ok" : "FAIL", rstr(h2m).c_str(), rval(h2m));
    ok_params = rsign(r2m) >= 0 && rsign(h2m) >= 0 && rsign(rsub(one, r)) >= 0 && rsign(rsub(one, h)) >= 0;
  } else {
    r_eff = one;
    h_eff = one;
    std::printf("PARAM lambda_lo=%s lambda_hi=%s r=1 h=1 marks=constant\n", rstr(lam_lo).c_str(),
                rstr(lam_hi).c_str());
  }

  double wf[3] = {1.0, rval(h_eff), rval(r_eff)};
  std::vector<Bounds> res;
  double hi_all = 0.0, lo_all = 0.0;
  for (auto& c : sccs) {
    res.push_back(power_bounds(c, wf, a.iters, a.tol, nullptr));
    hi_all = std::max(hi_all, res.back().hi);
    lo_all = std::max(lo_all, res.back().lo);
  }
  std::printf("RHO lo=%.12f hi=%.12f (floating Collatz-Wielandt bounds, max over SCCs)\n", lo_all, hi_all);
  Rat s;
  if (!a.s.empty())
    s = parse_rat(a.s);
  else
    s = mk((i128)std::floor(hi_all * (1 + 1e-7) * (double)a.den) + 1, a.den);
  Rat s2 = rmul(s, s);
  Rat s4m = rsub(radd(one, lam_lo), rmul(s2, s2));
  std::printf("PARAM s=%s (~%.12f) quartic_root(1+lambda_lo)=%.12f\n", rstr(s).c_str(), rval(s),
              std::pow(rval(radd(one, lam_lo)), 0.25));
  std::printf("CHECK s^4<1+lambda_lo %s margin=%s (~%.3e)\n", rsign(s4m) > 0 ? "ok" : "FAIL", rstr(s4m).c_str(),
              rval(s4m));
  i128 D = mulx(r_eff.d, h_eff.d);
  i128 W[3] = {D, mulx(h_eff.n, r_eff.d), mulx(r_eff.n, h_eff.d)};
  bool all_ok = true;
  for (size_t i = 0; i < sccs.size(); ++i) {
    CertResult cr = exact_check(sccs[i], res[i].x, W, s.n, s.d, D);
    bool ok = cr.violations == 0;
    all_ok = all_ok && ok;
    std::printf("CERT scc=%llu size=%llu rho_hi=%.12f %s violations=%llu min_int_margin=%s min_rel_margin=%.3e\n",
                (unsigned long long)sccs[i].id, (unsigned long long)sccs[i].n, res[i].hi, ok ? "ok" : "FAIL",
                (unsigned long long)cr.violations, i128str(cr.min_abs).c_str(), cr.min_rel);
  }
  bool verdict = all_ok && rsign(s4m) > 0 && ok_params;
  std::string reasons;
  if (!all_ok) reasons += "rows violate A v < s v (s at or below the spectral radius, or vector not converged)";
  if (rsign(s4m) <= 0) reasons += std::string(reasons.empty() ? "" : "; ") + "s^4 >= 1+lambda_lo";
  if (!ok_params) reasons += std::string(reasons.empty() ? "" : "; ") + "weight parameters below the required bounds";
  if (verdict)
    std::printf("VERDICT CERTIFIED\n");
  else
    std::printf("VERDICT NOT_CERTIFIED: %s\n", reasons.c_str());
  return verdict ? 0 : 1;
}
