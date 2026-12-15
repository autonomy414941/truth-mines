// H = 1 one-step geodesic transfer bound for bond percolation on Z^3.
//
// State: an L-step self-avoiding walk x_{t-L} .. x_t, translated so that
// x_{t-L} is the origin, reduced modulo the 48 lattice symmetries.
// Transition: append x_{t+1}; weight p * F(x_{t-L} .. x_{t+1}), where F is
// the local factor at the centre time t (see README.md).
//
// Weights use directed rounding to 62 fractional bits. A floating-point
// eigenvector proposes an integer witness. The final row comparisons use
// only integers, rounding upward for contraction and downward for growth.

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;
using i128 = __int128;

static const int DX[6] = {1, -1, 0, 0, 0, 0};
static const int DY[6] = {0, 0, 1, -1, 0, 0};
static const int DZ[6] = {0, 0, 0, 0, 1, -1};
static const int MAXL = 11;

// Known self-avoiding walk counts on Z^3 (OEIS A001412), used as a self-check.
static const u64 EXPECTED_WALKS = 41934150;
static const u64 EXPECTED_EXTENSIONS = 198842742;

static void die(const char* msg) {
  std::fprintf(stderr, "error: %s\n", msg);
  std::exit(2);
}

// ---------------------------------------------------------------- symmetries
static int SYM[48][6];
static std::vector<int> FIX[6];  // symmetries g with SYM[g][d] == 0 (+x)

static void build_symmetries() {
  const int perms[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
  int g = 0;
  for (const auto& pm : perms)
    for (int s = 0; s < 8; ++s, ++g)
      for (int d = 0; d < 6; ++d) {
        int axis = d >> 1, sign = d & 1;
        SYM[g][d] = 2 * pm[axis] + (sign ^ ((s >> axis) & 1));
      }
  for (int h = 0; h < 48; ++h)
    for (int d = 0; d < 6; ++d)
      if (SYM[h][d] == 0) FIX[d].push_back(h);
  for (int d = 0; d < 6; ++d)
    if (FIX[d].size() != 8) die("symmetry table");
}

// Canonical code of a step sequence: the lexicographically least base-6 code
// over the 48 symmetries. The least code starts with step 0, so only the 8
// symmetries sending st[0] to +x can attain it.
static u64 canon(const int* st, int n) {
  u64 best = ~0ULL;
  for (int g : FIX[st[0]]) {
    u64 c = 0;
    for (int i = 0; i < n; ++i) c = c * 6 + SYM[g][st[i]];
    if (c < best) best = c;
  }
  return best;
}

static void decode(u64 code, int n, int* st) {
  for (int i = n - 1; i >= 0; --i) {
    st[i] = int(code % 6);
    code /= 6;
  }
}

// ---------------------------------------------------------------- lattice box
struct Box {
  int R, S;
  int off[6];
  std::vector<int> cell;  // path index or -1
  explicit Box(int radius) : R(radius), S(2 * radius + 1), cell(size_t(S) * S * S, -1) {
    for (int d = 0; d < 6; ++d) off[d] = (DX[d] * S + DY[d]) * S + DZ[d];
  }
  int origin() const { return (R * S + R) * S + R; }
};

// ---------------------------------------------------------------- rationals
static i128 gcd128(i128 a, i128 b) {
  if (a < 0) a = -a;
  if (b < 0) b = -b;
  while (b) {
    i128 t = a % b;
    a = b;
    b = t;
  }
  return a;
}

struct Rat {
  i128 n, d;  // value n/d, d > 0
};

static Rat mk(i128 n, i128 d) {
  i128 g = gcd128(n, d);
  if (g == 0) g = 1;
  return {n / g, d / g};
}

static Rat avg(Rat a, Rat b) { return mk(a.n * b.d + b.n * a.d, 2 * a.d * b.d); }

// Local coefficients are dyadic intervals. Multiplying two endpoints with
// 62 fractional bits fits in an unsigned 128-bit integer.
static const int FRAC_BITS = 62;
static const int VEC_BITS = 56;
static const u64 ONE_FIX = 1ULL << FRAC_BITS;

// Directed rounding of x * 2^62 by binary long division.
static u64 fixed_weight(Rat x, bool upper) {
  if (x.n <= 0 || x.d <= 0 || x.n > x.d) die("factor outside (0,1]");
  if (x.n == x.d) return ONE_FIX;
  i128 rem = x.n;
  u64 q = 0;
  for (int i = 0; i < FRAC_BITS; ++i) {
    rem <<= 1;
    q <<= 1;
    if (rem >= x.d) {
      rem -= x.d;
      q |= 1;
    }
  }
  if (upper && rem > 0) q += 1;
  return q;
}

static u64 fixed_product(u64 a, u64 b, bool upper) {
  u128 prod = (u128)a * b;
  u128 q = prod >> FRAC_BITS;
  if (upper && (prod & (((u128)1 << FRAC_BITS) - 1))) q += 1;
  return (u64)q;
}

// ---------------------------------------------------------------- parameters
struct Params {
  i128 P, D;            // p = P/D
  i128 R1 = 8, R2 = 9;  // r = R1/R2
  double p() const { return double(P) / double(D); }
  double r() const { return double(R1) / double(R2); }
};

// ---------------------------------------------------------------- factor classes
// A local factor is determined by k (incident medium past chords) and the
// multiset of nontrivial (n, b, tie) triples of the g-type neighbours.
struct Triple {
  int n, b, tie;
};
struct ClassDesc {
  int k;
  std::vector<Triple> g;
};

static double g_float(const Triple& t, double p, double r) {
  if (t.n == 0) return 1.0;
  double q = 1.0 - p;
  auto G = [&](int b) { return std::max(r, 1.0 - b * p * p / (q + t.n * p)); };
  return t.tie ? 0.5 * (G(t.b + 1) + G(t.b)) : G(t.b);
}

static double class_value(const ClassDesc& c, double p, double r) {
  double q = 1.0 - p;
  double f = p;
  if (c.k > 0) f *= std::pow(q, c.k) / std::pow(r, c.k - 1);
  for (const auto& t : c.g) f *= g_float(t, p, r);
  return f;
}

static Rat g_exact(const Triple& t, const Params& pr) {
  if (t.n == 0) return {1, 1};
  auto G = [&](int b) -> Rat {
    // 1 - b p^2/(q + n p) = 1 - b P^2 / (D (D - P + n P))
    i128 den = pr.D * (pr.D - pr.P + t.n * pr.P);
    i128 num = den - b * pr.P * pr.P;
    if (num * pr.R2 < pr.R1 * den) return mk(pr.R1, pr.R2);
    return mk(num, den);
  };
  return t.tie ? avg(G(t.b + 1), G(t.b)) : G(t.b);
}

static Rat medium_exact(int k, const Params& pr) {
  // q^k / r^(k-1) = (D-P)^k R2^(k-1) / (D^k R1^(k-1))
  if (k == 0) return {1, 1};
  i128 n = 1, d = 1;
  for (int i = 0; i < k; ++i) {
    n *= pr.D - pr.P;
    d *= pr.D;
  }
  for (int i = 0; i < k - 1; ++i) {
    n *= pr.R2;
    d *= pr.R1;
  }
  return mk(n, d);
}

static u64 class_weight_fix(const ClassDesc& c, const Params& pr, bool upper) {
  u64 acc = fixed_weight(mk(pr.P, pr.D), upper);
  acc = fixed_product(acc, fixed_weight(medium_exact(c.k, pr), upper), upper);
  for (const auto& t : c.g)
    acc = fixed_product(acc, fixed_weight(g_exact(t, pr), upper), upper);
  return acc;
}

// ---------------------------------------------------------------- transfer graph
struct Graph {
  int L = 0;
  std::vector<u64> states;     // canonical codes, sorted
  std::vector<uint8_t> stab;   // stabiliser size of each state (orbit = 48/stab)
  std::vector<uint32_t> rowptr;
  std::vector<uint32_t> dst;
  std::vector<uint32_t> cls;
  std::vector<ClassDesc> classes;
};

static void enumerate_states(Graph& G) {
  const int L = G.L;
  Box box(L + 4);
  int st[MAXL];
  int pos[MAXL + 2];
  pos[0] = box.origin();
  box.cell[pos[0]] = 0;
  st[0] = 0;
  pos[1] = pos[0] + box.off[0];
  box.cell[pos[1]] = 1;
  // Iterative DFS over steps 1..L-1 with the first step fixed to +x.
  int depth = 1;
  int next_dir[MAXL + 1];
  next_dir[1] = 0;
  while (depth >= 1) {
    if (depth == L) {
      u64 own = 0;
      for (int i = 0; i < L; ++i) own = own * 6 + st[i];
      u64 best = ~0ULL;
      int stab = 0;
      for (int g : FIX[0]) {
        u64 c = 0;
        for (int i = 0; i < L; ++i) c = c * 6 + SYM[g][st[i]];
        if (c < best) best = c;
        if (c == own) ++stab;
      }
      if (best == own) {
        G.states.push_back(own);
        G.stab.push_back(uint8_t(stab));
      }
      --depth;
      box.cell[pos[depth + 1]] = -1;
      continue;
    }
    int d = next_dir[depth];
    if (d == 6) {
      --depth;
      if (depth >= 1) box.cell[pos[depth + 1]] = -1;
      continue;
    }
    next_dir[depth] = d + 1;
    if (d == (st[depth - 1] ^ 1)) continue;
    int np = pos[depth] + box.off[d];
    if (box.cell[np] != -1) continue;
    st[depth] = d;
    pos[depth + 1] = np;
    box.cell[np] = depth + 1;
    ++depth;
    if (depth < L) next_dir[depth] = 0;
  }
  if (!std::is_sorted(G.states.begin(), G.states.end())) die("states not sorted");
}

// Local factor class at the centre c = L of the window pos[0..L+1].
static u64 classify(const Box& box, const int* pos, int c, ClassDesc& out) {
  int k = 0;
  std::vector<Triple> g;
  for (int d = 0; d < 6; ++d) {
    int w = pos[c] + box.off[d];
    int s = box.cell[w];
    if (s == c - 1 || s == c + 1) continue;  // path edges
    if (s >= 0) {                            // past window vertex: medium chord
      if (c - s < 3) die("medium chord gap < 3");
      ++k;
      continue;
    }
    Triple t{0, 0, 0};
    for (int e = 0; e < 6; ++e) {
      int s2 = box.cell[w + box.off[e]];
      if (s2 < 0 || s2 >= c) continue;  // only past indices [t-L, t-1]
      ++t.n;
      int gap = c - s2;
      if (gap > 2)
        ++t.b;
      else if (gap == 2)
        t.tie = 1;
      else
        die("off-window neighbour adjacent to x_{t-1}");
    }
    if (t.n >= 1 && (t.b >= 1 || t.tie)) g.push_back(t);
  }
  std::sort(g.begin(), g.end(), [](const Triple& a, const Triple& b) {
    if (a.n != b.n) return a.n > b.n;
    if (a.b != b.b) return a.b > b.b;
    return a.tie > b.tie;
  });
  u64 key = u64(k);
  for (size_t i = 0; i < g.size(); ++i) {
    u64 code = u64((g[i].n * 32 + g[i].b) * 2 + g[i].tie + 1);
    key |= code << (4 + 12 * i);
  }
  out.k = k;
  out.g = g;
  return key;
}

static void build_transitions(Graph& G) {
  const int L = G.L;
  Box box(L + 4);
  std::map<u64, uint32_t> class_id;
  int st[MAXL], ns[MAXL];
  int pos[MAXL + 2];
  G.rowptr.assign(1, 0);
  for (size_t i = 0; i < G.states.size(); ++i) {
    decode(G.states[i], L, st);
    pos[0] = box.origin();
    box.cell[pos[0]] = 0;
    for (int j = 0; j < L; ++j) {
      pos[j + 1] = pos[j] + box.off[st[j]];
      if (box.cell[pos[j + 1]] != -1) die("state is not self-avoiding");
      box.cell[pos[j + 1]] = j + 1;
    }
    for (int d = 0; d < 6; ++d) {
      if (d == (st[L - 1] ^ 1)) continue;
      int y = pos[L] + box.off[d];
      if (box.cell[y] != -1) continue;
      pos[L + 1] = y;
      box.cell[y] = L + 1;
      ClassDesc desc;
      u64 key = classify(box, pos, L, desc);
      box.cell[y] = -1;
      auto it = class_id.find(key);
      uint32_t cid;
      if (it == class_id.end()) {
        cid = uint32_t(G.classes.size());
        class_id.emplace(key, cid);
        G.classes.push_back(desc);
      } else {
        cid = it->second;
      }
      for (int j = 0; j + 1 < L; ++j) ns[j] = st[j + 1];
      ns[L - 1] = d;
      u64 cc = canon(ns, L);
      auto f = std::lower_bound(G.states.begin(), G.states.end(), cc);
      if (f == G.states.end() || *f != cc) die("successor state missing");
      G.dst.push_back(uint32_t(f - G.states.begin()));
      G.cls.push_back(cid);
    }
    G.rowptr.push_back(uint32_t(G.dst.size()));
    for (int j = 0; j <= L; ++j) box.cell[pos[j]] = -1;
  }
}

// ---------------------------------------------------------------- power iteration
static void matvec(const Graph& G, const std::vector<double>& cv, const std::vector<double>& v,
                   std::vector<double>& w) {
  const size_t N = G.states.size();
  for (size_t i = 0; i < N; ++i) {
    double s = 0;
    for (uint32_t e = G.rowptr[i]; e < G.rowptr[i + 1]; ++e) s += cv[G.cls[e]] * v[G.dst[e]];
    w[i] = s;
  }
}

struct PowerResult {
  double rho, cw_lo, cw_hi;
  int iters;
};

static PowerResult power(const Graph& G, const std::vector<double>& cv, std::vector<double>& v,
                         int maxit, double tol) {
  const size_t N = G.states.size();
  std::vector<double> w(N);
  PowerResult res{0, 0, 0, 0};
  for (int it = 1; it <= maxit; ++it) {
    matvec(G, cv, v, w);
    double m = 0, lo = INFINITY, hi = 0;
    for (size_t i = 0; i < N; ++i) {
      m = std::max(m, w[i]);
      if (v[i] > 0) {
        double r = w[i] / v[i];
        lo = std::min(lo, r);
        hi = std::max(hi, r);
      }
    }
    if (m <= 0) die("power iteration: zero vector");
    double diff = 0;
    for (size_t i = 0; i < N; ++i) {
      double nv = w[i] / m;
      diff = std::max(diff, std::fabs(nv - v[i]));
      v[i] = nv;
    }
    res = {m, lo, hi, it};
    if (diff < tol && hi - lo < 1e3 * tol) break;
    if (diff < tol * 1e-2) break;
  }
  return res;
}

static std::vector<double> class_values(const Graph& G, double p, double r) {
  std::vector<double> cv(G.classes.size());
  for (size_t c = 0; c < cv.size(); ++c) cv[c] = class_value(G.classes[c], p, r);
  return cv;
}

// ---------------------------------------------------------------- certificate
// For nonnegative w, a zero entry imposes no restriction in Mw >= lambda w.
static bool check(const Graph& graph, const Params& pr, bool upper) {
  if ((pr.D - pr.P) * pr.R2 * pr.R2 > pr.R1 * pr.R1 * pr.D)
    die("chord side condition failed");
  const size_t size = graph.states.size();
  std::vector<double> v(size, 1.0);
  auto coefficients = class_values(graph, pr.p(), pr.r());
  auto estimate = power(graph, coefficients, v, 120, 1e-13);
  if (upper) {
    double lambda = (1.0 + estimate.cw_hi) / 2;
    for (double& x : v) x = std::max(x, std::ldexp(1.0, -30));
    for (int sweep = 0; sweep < 50; ++sweep) {
      bool changed = false;
      for (size_t i = 0; i < size; ++i) {
        double sum = 0;
        for (uint32_t e = graph.rowptr[i]; e < graph.rowptr[i + 1]; ++e)
          sum += coefficients[graph.cls[e]] * v[graph.dst[e]];
        if (sum > lambda * v[i]) {
          v[i] = (sum / lambda) * (1 + 1e-9);
          changed = true;
        }
      }
      if (!changed) break;
    }
  }
  const double maximum = *std::max_element(v.begin(), v.end());
  if (!(maximum > 0) || !std::isfinite(maximum)) die("invalid witness scale");
  std::vector<u64> witness(size);
  for (size_t i = 0; i < size; ++i) {
    double x = std::ldexp(v[i] / maximum, VEC_BITS);
    if (!(x >= 0 && x <= std::ldexp(1.0, VEC_BITS))) die("invalid vector entry");
    witness[i] = upper ? std::max<u64>(1, u64(std::ceil(x))) : u64(x);
  }
  std::vector<u64> weights;
  for (const auto& shape : graph.classes) weights.push_back(class_weight_fix(shape, pr, upper));

  // Cross-multiply against a fixed rational. Relative to rho=1 a margin
  // of 10^-5 suffices for all three densities. Each row sum is at most
  // 5 * 2^118. Round the margin up before adding or subtracting it.
  const u64 denominator = 100000;
  size_t failures = 0;
  for (size_t i = 0; i < size; ++i) {
    u128 target = (u128)witness[i] << FRAC_BITS;
    u128 margin = (target + denominator - 1) / denominator;
    u128 sum = 0;
    for (uint32_t e = graph.rowptr[i]; e < graph.rowptr[i + 1]; ++e)
      sum += (u128)weights[graph.cls[e]] * witness[graph.dst[e]];
    if (upper ? (sum > target - margin) : (sum < target + margin)) ++failures;
  }
  if (*std::max_element(witness.begin(), witness.end()) == 0) die("zero witness");
  std::printf("p=%llu/%llu, rho %s %s, failed rows=%zu\n",
              (unsigned long long)pr.P, (unsigned long long)pr.D, upper ? "<=" : ">=",
              upper ? "99999/100000" : "100001/100000", failures);
  return failures == 0;
}

int main(int argc, char** argv) {
  build_symmetries();
  Graph graph;
  graph.L = MAXL;
  enumerate_states(graph);
  build_transitions(graph);
  u64 walks = 0, windows = 0;
  for (size_t i = 0; i < graph.states.size(); ++i) {
    u64 orbit = 48 / graph.stab[i];
    walks += orbit;
    windows += orbit * (graph.rowptr[i + 1] - graph.rowptr[i]);
  }
  if (walks != EXPECTED_WALKS || windows != EXPECTED_EXTENSIONS)
    die("ordinary self-avoiding walk counts disagree");
  std::printf("%zu states, %zu extensions, %zu weight classes\n",
              graph.states.size(), graph.dst.size(), graph.classes.size());
  std::printf("oriented walks=%llu, oriented extensions=%llu\n",
              (unsigned long long)walks, (unsigned long long)windows);
  if (argc == 4 && std::strcmp(argv[1], "--check-contract") == 0) {
    long long p = std::atoll(argv[2]);
    long long d = std::atoll(argv[3]);
    if (p <= 0 || d <= 0 || p >= d) die("invalid rational density");
    return check(graph, {p, d}, true) ? 0 : 1;
  }
  if (argc != 1) die("usage: independent [--check-contract P D]");
  return check(graph, {22553, 100000}, true) && check(graph, {113, 500}, false)
         && check(graph, {1, 2}, false) ? 0 : 1;
}
