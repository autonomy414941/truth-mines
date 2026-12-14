// colony_verifier.cpp
//
// Rigorous integer upper bound for the discounted colony reproduction value
// V(seed) of the accelerated (trailing-fill) Exp(1) nearest-neighbour growth
// inside a finite box. README.md states the model, the recursion, the integer
// scheme and the induction showing that every stored integer is an upper bound.
//
// Build: g++ -O3 -std=c++17 -fopenmp -o colony_verifier colony_verifier.cpp

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

using u64 = std::uint64_t;
using u128 = unsigned __int128;

constexpr int kExitVerified = 0;
constexpr int kExitNotVerified = 1;
constexpr int kExitUsage = 2;
constexpr int kExitGuard = 3;

constexpr int kMaxH = 21;
constexpr int kMaxBits = 40;

[[noreturn]] void fail(int code, const char* fmt, ...) {
  std::va_list ap;
  va_start(ap, fmt);
  std::fputs("colony_verifier: ", stderr);
  std::vfprintf(stderr, fmt, ap);
  std::fputc('\n', stderr);
  va_end(ap);
  std::exit(code);
}

std::string u128_to_string(u128 v) {
  if (v == 0) return "0";
  std::string s;
  while (v != 0) {
    s.push_back(static_cast<char>('0' + static_cast<int>(v % 10)));
    v /= 10;
  }
  std::reverse(s.begin(), s.end());
  return s;
}

// ---------------------------------------------------------------------------
// Minimal unsigned big integer. It only serves the exact tilt powers s^x and
// one exact ceiling division per stored weight, so it favours clarity over
// speed. Little-endian 32-bit limbs without leading zero limbs.
// ---------------------------------------------------------------------------
class Big {
 public:
  Big() = default;
  explicit Big(u128 v) {
    while (v != 0) {
      limbs_.push_back(static_cast<std::uint32_t>(v));
      v >>= 32;
    }
  }

  bool is_zero() const { return limbs_.empty(); }

  std::size_t bit_length() const {
    if (limbs_.empty()) return 0;
    return 32 * (limbs_.size() - 1) +
           (32 - static_cast<std::size_t>(__builtin_clz(limbs_.back())));
  }

  Big shifted_left(std::size_t bits) const {
    if (is_zero()) return Big();
    const std::size_t words = bits / 32;
    const unsigned rest = static_cast<unsigned>(bits % 32);
    Big r;
    r.limbs_.assign(limbs_.size() + words + 1, 0);
    for (std::size_t i = 0; i < limbs_.size(); ++i) {
      const u64 v = static_cast<u64>(limbs_[i]) << rest;
      r.limbs_[i + words] |= static_cast<std::uint32_t>(v);
      r.limbs_[i + words + 1] |= static_cast<std::uint32_t>(v >> 32);
    }
    r.trim();
    return r;
  }

  // *this -= b. Requires *this >= b.
  void subtract(const Big& b) {
    if (b.limbs_.size() > limbs_.size()) fail(kExitGuard, "internal error: big integer underflow");
    u64 borrow = 0;
    for (std::size_t i = 0; i < limbs_.size(); ++i) {
      const u64 sub = (i < b.limbs_.size() ? b.limbs_[i] : 0) + borrow;
      const u64 cur = limbs_[i];
      if (cur >= sub) {
        limbs_[i] = static_cast<std::uint32_t>(cur - sub);
        borrow = 0;
      } else {
        limbs_[i] = static_cast<std::uint32_t>(cur + (u64{1} << 32) - sub);
        borrow = 1;
      }
    }
    if (borrow != 0) fail(kExitGuard, "internal error: big integer underflow");
    trim();
  }

  friend Big operator+(const Big& a, const Big& b) {
    Big r;
    const std::size_t len = std::max(a.limbs_.size(), b.limbs_.size());
    r.limbs_.assign(len + 1, 0);
    u64 carry = 0;
    for (std::size_t i = 0; i < len; ++i) {
      u64 cur = carry;
      if (i < a.limbs_.size()) cur += a.limbs_[i];
      if (i < b.limbs_.size()) cur += b.limbs_[i];
      r.limbs_[i] = static_cast<std::uint32_t>(cur);
      carry = cur >> 32;
    }
    r.limbs_[len] = static_cast<std::uint32_t>(carry);
    r.trim();
    return r;
  }

  friend Big operator*(const Big& a, const Big& b) {
    if (a.is_zero() || b.is_zero()) return Big();
    Big r;
    r.limbs_.assign(a.limbs_.size() + b.limbs_.size(), 0);
    for (std::size_t i = 0; i < a.limbs_.size(); ++i) {
      u64 carry = 0;
      for (std::size_t j = 0; j < b.limbs_.size(); ++j) {
        // (2^32-1)^2 + 2*(2^32-1) = 2^64-1, so this never wraps.
        const u64 cur = static_cast<u64>(a.limbs_[i]) * b.limbs_[j] + r.limbs_[i + j] + carry;
        r.limbs_[i + j] = static_cast<std::uint32_t>(cur);
        carry = cur >> 32;
      }
      for (std::size_t k = i + b.limbs_.size(); carry != 0; ++k) {
        const u64 cur = static_cast<u64>(r.limbs_[k]) + carry;
        r.limbs_[k] = static_cast<std::uint32_t>(cur);
        carry = cur >> 32;
      }
    }
    r.trim();
    return r;
  }

  friend int compare(const Big& a, const Big& b) {
    if (a.limbs_.size() != b.limbs_.size()) return a.limbs_.size() < b.limbs_.size() ? -1 : 1;
    for (std::size_t i = a.limbs_.size(); i-- > 0;) {
      if (a.limbs_[i] != b.limbs_[i]) return a.limbs_[i] < b.limbs_[i] ? -1 : 1;
    }
    return 0;
  }

 private:
  void trim() {
    while (!limbs_.empty() && limbs_.back() == 0) limbs_.pop_back();
  }

  std::vector<std::uint32_t> limbs_;
};

// ceil(num / den) by restoring long division. Returns false when the quotient
// might reach 2^125; the result is then unusable and the caller aborts.
bool ceil_div(const Big& num, const Big& den, u128& out) {
  if (den.is_zero()) fail(kExitGuard, "internal error: division by zero");
  if (num.is_zero()) {
    out = 0;
    return true;
  }
  const long nb = static_cast<long>(num.bit_length());
  const long db = static_cast<long>(den.bit_length());
  if (nb - db >= 124) return false;  // floor quotient < 2^(nb-db+1) <= 2^124
  Big rem = num;
  u128 quo = 0;
  for (long i = nb - db; i >= 0; --i) {
    const Big shifted = den.shifted_left(static_cast<std::size_t>(i));
    if (compare(rem, shifted) >= 0) {
      rem.subtract(shifted);
      quo |= u128{1} << i;
    }
  }
  if (!rem.is_zero()) quo += 1;
  out = quo;
  return true;
}

// ---------------------------------------------------------------------------
// Command line
// ---------------------------------------------------------------------------
struct Rational {
  u64 num = 0;
  u64 den = 0;
};

bool parse_u64(const std::string& s, u64& out) {
  if (s.empty() || s.size() > 20) return false;
  u128 v = 0;
  for (char ch : s) {
    if (ch < '0' || ch > '9') return false;
    v = v * 10 + static_cast<unsigned>(ch - '0');
  }
  if (v > UINT64_MAX) return false;
  out = static_cast<u64>(v);
  return true;
}

// Accepts "p/q", "123" or "1.25". The value is reduced; numerator and
// denominator must stay below 2^62.
bool parse_rational(const std::string& text, Rational& out) {
  u128 num = 0;
  u128 den = 1;
  const std::size_t slash = text.find('/');
  const std::size_t dot = text.find('.');
  if (slash != std::string::npos) {
    u64 n = 0, d = 0;
    if (!parse_u64(text.substr(0, slash), n) || !parse_u64(text.substr(slash + 1), d)) return false;
    num = n;
    den = d;
  } else if (dot != std::string::npos) {
    const std::string int_part = text.substr(0, dot);
    const std::string frac_part = text.substr(dot + 1);
    if (frac_part.empty() || frac_part.size() > 18) return false;
    u64 i = 0, f = 0;
    if (!int_part.empty() && !parse_u64(int_part, i)) return false;
    if (!parse_u64(frac_part, f)) return false;
    den = 1;
    for (std::size_t k = 0; k < frac_part.size(); ++k) den *= 10;
    num = static_cast<u128>(i) * den + f;
  } else {
    u64 n = 0;
    if (!parse_u64(text, n)) return false;
    num = n;
  }
  if (den == 0) return false;
  u128 x = num, y = den;
  while (y != 0) {
    const u128 r = x % y;
    x = y;
    y = r;
  }
  num /= x;
  den /= x;
  if (num >= (u128{1} << 62) || den >= (u128{1} << 62)) return false;
  out.num = static_cast<u64>(num);
  out.den = static_cast<u64>(den);
  return true;
}

// Accepts plain digits, "1eN" or "10^N".
bool parse_scale(const std::string& text, u64& out) {
  u64 mantissa = 0, exponent = 0;
  const std::size_t e = text.find_first_of("eE");
  if (e != std::string::npos) {
    if (!parse_u64(text.substr(0, e), mantissa) || !parse_u64(text.substr(e + 1), exponent)) return false;
  } else if (text.rfind("10^", 0) == 0) {
    mantissa = 1;
    if (!parse_u64(text.substr(3), exponent)) return false;
  } else {
    return parse_u64(text, out);
  }
  u128 v = mantissa;
  for (u64 i = 0; i < exponent; ++i) {
    v *= 10;
    if (v > UINT64_MAX) return false;
  }
  out = static_cast<u64>(v);
  return true;
}

struct Options {
  long L = -1, R = -1, H = -1, D = -1;
  Rational theta;
  Rational s;
  bool have_theta = false, have_s = false;
  u64 scale = 1000000000000ULL;  // 10^12
  int threads = 0;
  int lo_bits = -1;
  double max_mem_gib = 64.0;
  std::string dump_path;
  bool quiet = false;
};

void print_usage() {
  std::fputs(
      "usage: colony_verifier --L <int> --R <int> --H <odd int> --D <int>\n"
      "                       --theta <rational> --s <rational> [options]\n"
      "\n"
      "Box columns x=-L..R, rows y=-b..b with H=2b+1, seed (0,0), trailing depth D.\n"
      "Prints one JSON line on stdout. Exit 0: V(seed) < 1 verified.\n"
      "Exit 1: upper bound >= 1 (not verified). Exit 2: usage. Exit 3: guard tripped.\n"
      "\n"
      "options:\n"
      "  --scale N        fixed-point scale S (digits, 1eN or 10^N; default 1e12)\n"
      "  --threads N      OpenMP threads (default: runtime default)\n"
      "  --lo-bits N      bits per sequential block in the in-level sweep (default: auto)\n"
      "  --max-mem-gib X  refuse to run if the estimated peak exceeds X GiB (default 64)\n"
      "  --dump-weights F write the per-level integer weights as JSON to F\n"
      "  --quiet          no per-level progress on stderr\n"
      "rationals: p/q, integer, or decimal such as 1.15 (parsed exactly)\n",
      stderr);
}

long parse_long_arg(const std::string& key, const std::string& value) {
  u64 v = 0;
  if (!parse_u64(value, v) || v > 1000000) fail(kExitUsage, "bad value for --%s: '%s'", key.c_str(), value.c_str());
  return static_cast<long>(v);
}

Options parse_options(int argc, char** argv) {
  Options opt;
  for (int i = 1; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg == "--help" || arg == "-h") {
      print_usage();
      std::exit(kExitUsage);
    }
    if (arg.rfind("--", 0) != 0) fail(kExitUsage, "unexpected argument '%s'", arg.c_str());
    std::string key = arg.substr(2);
    if (key == "quiet") {
      opt.quiet = true;
      continue;
    }
    std::string value;
    const std::size_t eq = key.find('=');
    if (eq != std::string::npos) {
      value = key.substr(eq + 1);
      key = key.substr(0, eq);
    } else {
      if (i + 1 >= argc) fail(kExitUsage, "missing value for --%s", key.c_str());
      value = argv[++i];
    }
    if (key == "L") opt.L = parse_long_arg(key, value);
    else if (key == "R") opt.R = parse_long_arg(key, value);
    else if (key == "H") opt.H = parse_long_arg(key, value);
    else if (key == "D") opt.D = parse_long_arg(key, value);
    else if (key == "theta") {
      if (!parse_rational(value, opt.theta)) fail(kExitUsage, "bad --theta '%s'", value.c_str());
      opt.have_theta = true;
    } else if (key == "s") {
      if (!parse_rational(value, opt.s)) fail(kExitUsage, "bad --s '%s'", value.c_str());
      opt.have_s = true;
    } else if (key == "scale") {
      if (!parse_scale(value, opt.scale)) fail(kExitUsage, "bad --scale '%s'", value.c_str());
    } else if (key == "threads") opt.threads = static_cast<int>(parse_long_arg(key, value));
    else if (key == "lo-bits") opt.lo_bits = static_cast<int>(parse_long_arg(key, value));
    else if (key == "max-mem-gib") {
      char* end = nullptr;
      opt.max_mem_gib = std::strtod(value.c_str(), &end);
      if (end == value.c_str() || *end != '\0' || !(opt.max_mem_gib > 0)) fail(kExitUsage, "bad --max-mem-gib");
    } else if (key == "dump-weights") opt.dump_path = value;
    else fail(kExitUsage, "unknown option --%s", key.c_str());
  }
  return opt;
}

// ---------------------------------------------------------------------------
// Model and exact per-level integer weights
// ---------------------------------------------------------------------------
struct Model {
  int L = 0, R = 0, H = 1, b = 0, D = 1;
  u64 p = 1, q = 1;  // theta = p/q
  u64 a = 1, c = 1;  // s = a/c
  u64 S = 1;         // fixed-point scale
};

// Window column j (0 = oldest, D-1 = leading) at level k has abscissa
// x = k-D+1+j; row bit i has ordinate y = i-b. Values of level-k states are
// stored in units of 2^e / S, i.e. table = ceil-upper-bound of S*V/2^e.
struct Level {
  unsigned e = 0;           // e_k = floor(log2(s^k)), exact
  int jmin = 0;             // first window column inside the box
  bool left_filled = false;  // column k-D exists (and is therefore infected)
  u64 fill = 0;             // >= S*p/(p+q) * B(columns <= k-D) / 2^e
  std::vector<u64> cell;    // [j*H+i] >= S*p/(p+q) * exit weight of cell / 2^e
  u64 emax = 0;             // fill + sum(cell), checked < 2^64
};

struct Weights {
  std::vector<Level> levels;  // index k = 0..R
  u64 terminal = 0;           // >= S*q/(p+q) * B(box) / 2^{e_R} = S*V(full box)/2^{e_R}
};

u64 checked_weight(const Big& num, const Big& den, u128 limit, const char* what, int k) {
  u128 v = 0;
  if (!ceil_div(num, den, v) || v >= limit) {
    fail(kExitGuard, "%s at level %d does not fit the integer range; lower --scale", what, k);
  }
  return static_cast<u64>(v);
}

Weights compute_weights(const Model& m) {
  const int span = m.L + m.R + 2;
  std::vector<Big> pa(span + 1), pc(span + 1);
  pa[0] = Big(1);
  pc[0] = Big(1);
  for (int i = 1; i <= span; ++i) {
    pa[i] = pa[i - 1] * Big(m.a);
    pc[i] = pc[i - 1] * Big(m.c);
  }
  // tilt[x_out + L + 1] = s^{x_out} * common, for x_out in [-L-1, R+1].
  const Big common = pa[m.L + 1] * pc[m.R + 1];
  std::vector<Big> tilt(span + 1);
  for (int xo = -m.L - 1; xo <= m.R + 1; ++xo) tilt[xo + m.L + 1] = pa[xo + m.L + 1] * pc[m.R + 1 - xo];

  auto in_box = [&](int x, int y) { return x >= -m.L && x <= m.R && y >= -m.b && y <= m.b; };
  // Sum of s^{x_out} over the lattice neighbours of (x,y) outside the box,
  // times `common`. A corner cell has two such neighbours; each external
  // point has exactly one neighbour in the box, so this counts every
  // external edge exactly once.
  auto exit_num = [&](int x, int y) {
    Big w;
    const int dx[4] = {1, -1, 0, 0};
    const int dy[4] = {0, 0, 1, -1};
    for (int d = 0; d < 4; ++d) {
      const int ox = x + dx[d], oy = y + dy[d];
      if (!in_box(ox, oy)) w = w + tilt[ox + m.L + 1];
    }
    return w;
  };

  std::vector<Big> prefix(m.L + m.R + 1);  // [x+L]: all cells with column <= x
  Big running;
  for (int x = -m.L; x <= m.R; ++x) {
    for (int y = -m.b; y <= m.b; ++y) running = running + exit_num(x, y);
    prefix[x + m.L] = running;
  }

  const Big sp(static_cast<u128>(m.S) * m.p);
  const Big sq(static_cast<u128>(m.S) * m.q);
  const Big pq_common = Big(static_cast<u128>(m.p) + m.q) * common;
  const u128 cell_limit = u128{1} << 63;
  const u128 u64_limit = u128{1} << 64;

  Weights w;
  w.levels.resize(m.R + 1);
  for (int k = 0; k <= m.R; ++k) {
    Level& lv = w.levels[k];
    std::size_t e = pa[k].bit_length() - pc[k].bit_length();  // s >= 1, so no underflow
    if (compare(pc[k].shifted_left(e), pa[k]) > 0) --e;
    lv.e = static_cast<unsigned>(e);
    const Big den = pq_common.shifted_left(e);

    lv.jmin = std::max(0, -m.L - (k - m.D + 1));
    lv.cell.assign(static_cast<std::size_t>(m.D) * m.H, 0);
    for (int j = lv.jmin; j < m.D; ++j) {
      const int x = k - m.D + 1 + j;
      for (int i = 0; i < m.H; ++i) {
        lv.cell[j * m.H + i] = checked_weight(sp * exit_num(x, i - m.b), den, cell_limit, "cell weight", k);
      }
    }
    const int xf = k - m.D;
    lv.left_filled = (lv.jmin == 0) && (xf >= -m.L);
    if (xf >= -m.L) lv.fill = checked_weight(sp * prefix[xf + m.L], den, cell_limit, "filled-column weight", k);

    u128 emax = lv.fill;
    for (u64 v : lv.cell) emax += v;
    if (emax >= u64_limit) fail(kExitGuard, "exit weight sum at level %d exceeds 2^64; lower --scale", k);
    lv.emax = static_cast<u64>(emax);
  }
  // Terminal all-filled identity: V(full box) = B(box)/(1+theta) = q B/(p+q).
  w.terminal = checked_weight(sq * prefix[m.L + m.R], pq_common.shifted_left(w.levels[m.R].e), u64_limit,
                              "terminal value", m.R);
  return w;
}

void write_dump(const std::string& path, const Model& m, const Weights& w) {
  std::FILE* f = std::fopen(path.c_str(), "w");
  if (f == nullptr) fail(kExitUsage, "cannot open dump file '%s'", path.c_str());
  std::fprintf(f, "{\"L\":%d,\"R\":%d,\"H\":%d,\"D\":%d,\"theta\":\"%llu/%llu\",\"s\":\"%llu/%llu\",\"scale\":%llu,",
               m.L, m.R, m.H, m.D, static_cast<unsigned long long>(m.p), static_cast<unsigned long long>(m.q),
               static_cast<unsigned long long>(m.a), static_cast<unsigned long long>(m.c),
               static_cast<unsigned long long>(m.S));
  std::fprintf(f, "\"terminal\":%llu,\"levels\":[", static_cast<unsigned long long>(w.terminal));
  for (std::size_t k = 0; k < w.levels.size(); ++k) {
    const Level& lv = w.levels[k];
    std::fprintf(f, "%s{\"k\":%zu,\"e\":%u,\"jmin\":%d,\"left_filled\":%s,\"fill\":%llu,\"cell\":[", k ? "," : "", k,
                 lv.e, lv.jmin, lv.left_filled ? "true" : "false", static_cast<unsigned long long>(lv.fill));
    for (std::size_t i = 0; i < lv.cell.size(); ++i) {
      std::fprintf(f, "%s%llu", i ? "," : "", static_cast<unsigned long long>(lv.cell[i]));
    }
    std::fputs("]}", f);
  }
  std::fputs("]}\n", f);
  if (std::fclose(f) != 0) fail(kExitUsage, "cannot write dump file '%s'", path.c_str());
}

// ---------------------------------------------------------------------------
// Dynamic programme
// ---------------------------------------------------------------------------
inline u64 mix64(u64 z) {
  z += 0x9e3779b97f4a7c15ULL;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

struct DpResult {
  u64 seed_value = 0;  // >= S * V(seed)  (e_0 = 0)
  u64 checksum = 0;    // order-independent digest of every computed state
  u64 max_value = 0;
};

using Clock = std::chrono::steady_clock;

double seconds_since(Clock::time_point t0) {
  return std::chrono::duration<double>(Clock::now() - t0).count();
}

// State at level k: leading column k, columns <= k-D fully infected, window
// columns k-D+1..k given by an n=D*H bit mask A (bit j*H+i = cell (k-D+1+j, i-b)).
// Children of A within the level are A|bit (numerically larger); an advance
// moves to level k+1 with mask (A>>H) | bit((D-1)H+i). Levels are therefore
// processed from R down to 0, and inside a level in an order where A|bit is
// always finished before A.
DpResult run_dp(const Model& m, const Weights& wt, int lo_bits, bool quiet) {
  const int H = m.H, D = m.D, n = H * D;
  const u64 full = (u64{1} << n) - 1;
  const u64 col_mask = (u64{1} << H) - 1;
  u64 row_bottom = 0, row_top = 0;
  for (int j = 0; j < D; ++j) {
    row_bottom |= u64{1} << (j * H);
    row_top |= u64{1} << (j * H + H - 1);
  }
  const u64 not_bottom = full & ~row_bottom;
  const u64 not_top = full & ~row_top;
  const int lead_shift = (D - 1) * H;
  const std::size_t table_size = std::size_t{1} << n;
  const std::size_t slice_states = std::size_t{1} << lead_shift;

  // Block decomposition for parallelism: A = (hi << t) | lo. Blocks whose hi
  // parts have equal popcount never read each other; within a block lo runs
  // downwards, so A|bit with bit < t is finished before A.
  const int t = lo_bits;
  const int h = n - t;
  std::vector<std::vector<u64>> groups(static_cast<std::size_t>(h) + 1);
  for (u64 hi = 0; hi < (u64{1} << h); ++hi) groups[__builtin_popcountll(hi)].push_back(hi);
  const u64 lo_count = u64{1} << t;

  std::unique_ptr<u64[]> table(new u64[table_size]);
  std::vector<u64> slice(slice_states * static_cast<std::size_t>(H), 0);
  std::vector<u64> col_tab(static_cast<std::size_t>(D) << H);
  u64* const T = table.get();

#pragma omp parallel for schedule(static)
  for (long long i = 0; i < static_cast<long long>(table_size); ++i) T[i] = 0;

  const u64 p = m.p, q = m.q;
  DpResult res;
  u64 checksum = 0x6a09e667f3bcc909ULL;

  for (int k = m.R; k >= 0; --k) {
    const Clock::time_point t0 = Clock::now();
    const Level& lv = wt.levels[k];
    for (int j = 0; j < D; ++j) {
      for (u64 mask = 0; mask <= col_mask; ++mask) {
        u64 sum = 0;
        for (int i = 0; i < H; ++i) {
          if ((mask >> i) & 1) sum += lv.cell[j * H + i];
        }
        col_tab[(static_cast<std::size_t>(j) << H) | mask] = sum;
      }
    }
    u64 valid = 0;
    for (int j = lv.jmin; j < D; ++j) valid |= col_mask << (j * H);
    const u64 invalid = full & ~valid;
    const u64 left_in = lv.left_filled ? col_mask : 0;  // column 0 cells with an infected west neighbour
    const bool advance = k < m.R;
    const u64 fill = lv.fill;
    const u64 terminal = wt.terminal;
    const u64* const SL = slice.data();
    const u64* const CT = col_tab.data();
    const bool last_level = (k == m.R);

    u64 level_max = 0, level_sum = 0;
    int overflow = 0, logic_error = 0;

    for (int pc = h; pc >= 0; --pc) {
      const std::vector<u64>& grp = groups[pc];
      const long long gsize = static_cast<long long>(grp.size());
#pragma omp parallel for schedule(dynamic, 1) reduction(max : level_max) reduction(+ : level_sum) \
    reduction(| : overflow, logic_error)
      for (long long gi = 0; gi < gsize; ++gi) {
        const u64 hi_part = grp[gi] << t;
        if (hi_part & invalid) continue;
        if (t <= lead_shift && (hi_part >> lead_shift) == 0) continue;
        for (u64 lo = lo_count; lo-- > 0;) {
          const u64 A = hi_part | lo;
          if (A & invalid) continue;
          const u64 lead = A >> lead_shift;
          if (lead == 0) continue;  // not a state: the leading column is never empty

          // Healthy window cells and, per direction, those with an infected neighbour.
          const u64 healthy = valid & ~A;
          const u64 from_below = (A << 1) & not_bottom & healthy;
          const u64 from_above = (A >> 1) & not_top & healthy;
          const u64 from_west = ((A << H) | left_in) & healthy;
          const u64 from_east = (A >> H) & healthy;
          unsigned r = static_cast<unsigned>(__builtin_popcountll(from_below) + __builtin_popcountll(from_above) +
                                             __builtin_popcountll(from_west) + __builtin_popcountll(from_east));
          u128 acc = 0;
          u64 frontier = from_below | from_above | from_west | from_east;
          while (frontier != 0) {
            const int v = __builtin_ctzll(frontier);
            frontier &= frontier - 1;
            const u64 mult = ((from_below >> v) & 1) + ((from_above >> v) & 1) + ((from_west >> v) & 1) +
                             ((from_east >> v) & 1);
            acc += static_cast<u128>(mult) * T[A | (u64{1} << v)];
          }
          if (advance) {
            // One edge from each leading-column cell to column k+1.
            r += static_cast<unsigned>(__builtin_popcountll(lead));
            const u64* row = SL + (A >> H) * static_cast<u64>(H);
            u64 l = lead;
            while (l != 0) {
              const int i = __builtin_ctzll(l);
              l &= l - 1;
              acc += row[i];
            }
          }

          u64 E = fill;
          for (int j = 0; j < D; ++j) E += CT[(static_cast<std::size_t>(j) << H) | ((A >> (j * H)) & col_mask)];

          u64 value;
          if (r == 0) {
            // Only the completely infected box has no inside infection edge.
            if (!last_level || A != valid) logic_error = 1;
            value = terminal;
          } else {
            const u128 num = static_cast<u128>(q) * (static_cast<u128>(E) + acc);
            const u64 den = p + q * r;
            u128 quo;
            if ((num >> 64) == 0) {
              const u64 n64 = static_cast<u64>(num);
              quo = n64 / den + (n64 % den != 0 ? 1 : 0);
            } else {
              quo = num / den + (num % den != 0 ? 1 : 0);
            }
            if ((quo >> 64) != 0) {
              overflow = 1;
              value = ~u64{0};
            } else {
              value = static_cast<u64>(quo);
            }
          }
          T[A] = value;
          if (value > level_max) level_max = value;
          level_sum += mix64(mix64(A ^ (static_cast<u64>(k) << 40)) ^ value);
        }
      }
    }
    if (logic_error) fail(kExitGuard, "internal error: state without inside edges at level %d", k);
    if (overflow) {
      fail(kExitGuard, "value exceeds 2^64-1 at level %d (units 2^%u/S); result inconclusive, lower --scale", k,
           lv.e);
    }
    checksum = mix64(checksum ^ level_sum);
    if (level_max > res.max_value) res.max_value = level_max;

    if (k > 0) {
      // Slice for level k-1: values of level-k states whose leading column is
      // a single cell, converted exactly to level-(k-1) units.
      const unsigned shift = lv.e - wt.levels[k - 1].e;
      if (shift >= 64) fail(kExitGuard, "normalisation step too large at level %d", k);
      int slice_overflow = 0;
#pragma omp parallel for schedule(static) reduction(| : slice_overflow)
      for (long long mm = 0; mm < static_cast<long long>(slice_states); ++mm) {
        const u64 mbits = static_cast<u64>(mm);
        for (int i = 0; i < H; ++i) {
          const u64 child = mbits | (u64{1} << (lead_shift + i));
          u64 v = 0;
          // A mask with bits in a column outside the box is never queried:
          // level k-1 states have no such bits and the columns line up.
          if ((child & invalid) == 0) {
            v = T[child];
            if (shift != 0 && (v >> (64 - shift)) != 0) slice_overflow = 1;
            v <<= shift;
          }
          slice[static_cast<std::size_t>(mm) * H + i] = v;
        }
      }
      if (slice_overflow) fail(kExitGuard, "level-%d value overflows after normalisation; lower --scale", k);
    }
    if (!quiet) {
      std::fprintf(stderr, "level %d/%d e=%u max=%llu %.3fs\n", k, m.R, lv.e,
                   static_cast<unsigned long long>(level_max), seconds_since(t0));
    }
  }
  res.seed_value = T[u64{1} << (lead_shift + m.b)];
  res.checksum = checksum;
  return res;
}

// num/den rounded up to `digits` decimals.
std::string ceil_decimal(u64 num, u64 den, int digits) {
  u128 pow10 = 1;
  for (int i = 0; i < digits; ++i) pow10 *= 10;
  const u128 scaled_num = static_cast<u128>(num) * pow10;
  const u128 x = scaled_num / den + (scaled_num % den != 0 ? 1 : 0);
  std::string frac = u128_to_string(x % pow10);
  frac.insert(0, static_cast<std::size_t>(digits) - frac.size(), '0');
  return u128_to_string(x / pow10) + "." + frac;
}

}  // namespace

int main(int argc, char** argv) {
  const Options opt = parse_options(argc, argv);
  if (opt.L < 0 || opt.R < 0 || opt.H < 0 || opt.D < 0 || !opt.have_theta || !opt.have_s) {
    print_usage();
    fail(kExitUsage, "--L, --R, --H, --D, --theta and --s are required");
  }
  if (opt.H % 2 == 0 || opt.H > kMaxH) fail(kExitUsage, "H must be odd and at most %d", kMaxH);
  if (opt.D < 1) fail(kExitUsage, "D must be at least 1");
  if (opt.H * opt.D > kMaxBits) fail(kExitUsage, "H*D must be at most %d", kMaxBits);
  if (opt.L + opt.R > 100000) fail(kExitUsage, "L+R too large");
  if (opt.theta.num == 0) fail(kExitUsage, "theta must be positive");
  if (opt.s.num < opt.s.den) fail(kExitUsage, "s must be at least 1");
  if (opt.scale == 0) fail(kExitUsage, "scale must be positive");

  Model m;
  m.L = static_cast<int>(opt.L);
  m.R = static_cast<int>(opt.R);
  m.H = static_cast<int>(opt.H);
  m.b = (m.H - 1) / 2;
  m.D = static_cast<int>(opt.D);
  m.p = opt.theta.num;
  m.q = opt.theta.den;
  m.a = opt.s.num;
  m.c = opt.s.den;
  m.S = opt.scale;
  const int n = m.H * m.D;

  // Static guard: with r <= rmax inside edges and every child value < 2^64,
  // q*(E + sum) < q*(rmax+1)*2^64 < 2^128 and p + q*r < 2^64.
  const u128 rmax = static_cast<u128>(5) * n;
  if (static_cast<u128>(m.q) * (rmax + 2) >= (u128{1} << 64) ||
      static_cast<u128>(m.p) + static_cast<u128>(m.q) * rmax >= (u128{1} << 64)) {
    fail(kExitGuard, "theta numerator/denominator too large for the 128-bit guard");
  }

  int lo_bits = opt.lo_bits;
  if (lo_bits < 0) lo_bits = (n <= 12) ? n : std::min(16, std::max(10, n - 12));
  if (lo_bits > n) fail(kExitUsage, "--lo-bits must be at most H*D = %d", n);

  const double gib = 1024.0 * 1024.0 * 1024.0;
  const double table_bytes = 8.0 * std::ldexp(1.0, n);
  const double slice_bytes = 8.0 * m.H * std::ldexp(1.0, (m.D - 1) * m.H);
  const double aux_bytes = 8.0 * m.D * std::ldexp(1.0, m.H) + 8.0 * std::ldexp(1.0, n - lo_bits);
  const double est = (table_bytes + slice_bytes + aux_bytes) / gib;
  if (est > opt.max_mem_gib) {
    fail(kExitUsage, "estimated peak %.2f GiB exceeds --max-mem-gib %.2f", est, opt.max_mem_gib);
  }

#ifdef _OPENMP
  if (opt.threads > 0) omp_set_num_threads(opt.threads);
  const int threads = omp_get_max_threads();
#else
  const int threads = 1;
#endif
  if (!opt.quiet) {
    std::fprintf(stderr,
                 "colony_verifier: L=%d R=%d H=%d D=%d theta=%llu/%llu s=%llu/%llu S=%llu threads=%d "
                 "lo_bits=%d est_peak=%.3f GiB\n",
                 m.L, m.R, m.H, m.D, static_cast<unsigned long long>(m.p), static_cast<unsigned long long>(m.q),
                 static_cast<unsigned long long>(m.a), static_cast<unsigned long long>(m.c),
                 static_cast<unsigned long long>(m.S), threads, lo_bits, est);
  }

  const Clock::time_point start = Clock::now();
  const Weights wt = compute_weights(m);
  if (!opt.dump_path.empty()) write_dump(opt.dump_path, m, wt);
  const DpResult res = run_dp(m, wt, lo_bits, opt.quiet);
  const bool verified = res.seed_value < m.S;

  const double log_s_over_theta =
      std::log(static_cast<double>(m.a) / static_cast<double>(m.c)) / (static_cast<double>(m.p) / m.q);
  std::printf(
      "{\"tool\":\"colony_verifier\",\"L\":%d,\"R\":%d,\"H\":%d,\"D\":%d,\"theta\":\"%llu/%llu\",\"s\":\"%llu/%llu\","
      "\"scale\":%llu,\"V_upper_scaled\":%llu,\"V_upper_ceil12\":\"%s\",\"verified\":%s,"
      "\"log_s_over_theta\":%.12g,\"checksum\":\"%016llx\",\"max_level_value\":%llu,\"seconds\":%.3f}\n",
      m.L, m.R, m.H, m.D, static_cast<unsigned long long>(m.p), static_cast<unsigned long long>(m.q),
      static_cast<unsigned long long>(m.a), static_cast<unsigned long long>(m.c),
      static_cast<unsigned long long>(m.S), static_cast<unsigned long long>(res.seed_value),
      ceil_decimal(res.seed_value, m.S, 12).c_str(), verified ? "true" : "false", log_s_over_theta,
      static_cast<unsigned long long>(res.checksum), static_cast<unsigned long long>(res.max_value),
      seconds_since(start));
  if (!opt.quiet) {
    std::fprintf(stderr, "V(seed) <= %llu/%llu %s 1: %s\n", static_cast<unsigned long long>(res.seed_value),
                 static_cast<unsigned long long>(m.S), verified ? "<" : ">=",
                 verified ? "VERIFIED (mu >= log(s)/theta)" : "NOT VERIFIED");
  }
  return verified ? kExitVerified : kExitNotVerified;
}
