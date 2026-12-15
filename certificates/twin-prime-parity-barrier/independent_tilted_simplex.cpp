// Independent C++20 pure-BigInt set-partition verifier for ContinuousTiltedSimplexFunctional.
// Zero floating-point operations: clears all Dirichlet simplex denominators exactly via
// M_COMMON = (8!)^2 * prod_{d=1}^{20} (k + d) and checks exact integer inequalities.

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace {

[[noreturn]] void fail(const std::string& msg) {
  std::cerr << "FAIL: " << msg << "\n";
  std::exit(1);
}

struct BigInt {
  static constexpr uint64_t BASE = 1000000000ULL;
  int sign = 0;  // -1, 0, +1
  std::vector<uint32_t> limbs;

  BigInt() = default;
  explicit BigInt(int64_t v) {
    if (v == 0) return;
    sign = (v < 0) ? -1 : 1;
    uint64_t u = (v < 0) ? static_cast<uint64_t>(-(v + 1)) + 1ULL : static_cast<uint64_t>(v);
    while (u > 0) {
      limbs.push_back(static_cast<uint32_t>(u % BASE));
      u /= BASE;
    }
  }

  void trim() {
    while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
    if (limbs.empty()) sign = 0;
  }

  static int cmp_abs(const BigInt& a, const BigInt& b) {
    if (a.limbs.size() != b.limbs.size()) return (a.limbs.size() < b.limbs.size()) ? -1 : 1;
    for (size_t i = a.limbs.size(); i-- > 0;) {
      if (a.limbs[i] != b.limbs[i]) return (a.limbs[i] < b.limbs[i]) ? -1 : 1;
    }
    return 0;
  }

  int cmp(const BigInt& o) const {
    if (sign != o.sign) return (sign < o.sign) ? -1 : 1;
    if (sign == 0) return 0;
    return sign * cmp_abs(*this, o);
  }
  bool operator==(const BigInt& o) const { return cmp(o) == 0; }
  bool operator<(const BigInt& o) const { return cmp(o) < 0; }
  bool operator>(const BigInt& o) const { return cmp(o) > 0; }

  static BigInt add_abs(const BigInt& a, const BigInt& b) {
    BigInt r;
    r.sign = 1;
    size_t n = std::max(a.limbs.size(), b.limbs.size());
    r.limbs.resize(n, 0);
    uint64_t carry = 0;
    for (size_t i = 0; i < n; ++i) {
      uint64_t s = carry + (i < a.limbs.size() ? a.limbs[i] : 0ULL) +
                   (i < b.limbs.size() ? b.limbs[i] : 0ULL);
      r.limbs[i] = static_cast<uint32_t>(s % BASE);
      carry = s / BASE;
    }
    if (carry) r.limbs.push_back(static_cast<uint32_t>(carry));
    r.trim();
    return r;
  }

  static BigInt sub_abs(const BigInt& a, const BigInt& b) {  // |a| >= |b|
    BigInt r;
    r.sign = 1;
    r.limbs.resize(a.limbs.size(), 0);
    int64_t borrow = 0;
    for (size_t i = 0; i < a.limbs.size(); ++i) {
      int64_t d = static_cast<int64_t>(a.limbs[i]) -
                  (i < b.limbs.size() ? static_cast<int64_t>(b.limbs[i]) : 0LL) - borrow;
      if (d < 0) {
        d += static_cast<int64_t>(BASE);
        borrow = 1;
      } else {
        borrow = 0;
      }
      r.limbs[i] = static_cast<uint32_t>(d);
    }
    r.trim();
    return r;
  }

  BigInt operator-() const {
    BigInt r = *this;
    r.sign = -r.sign;
    return r;
  }

  BigInt operator+(const BigInt& o) const {
    if (sign == 0) return o;
    if (o.sign == 0) return *this;
    if (sign == o.sign) {
      BigInt r = add_abs(*this, o);
      r.sign = sign;
      return r;
    }
    int c = cmp_abs(*this, o);
    if (c == 0) return BigInt(0);
    if (c > 0) {
      BigInt r = sub_abs(*this, o);
      r.sign = sign;
      return r;
    }
    BigInt r = sub_abs(o, *this);
    r.sign = o.sign;
    return r;
  }

  BigInt operator-(const BigInt& o) const { return *this + (-o); }

  BigInt operator*(const BigInt& o) const {
    if (sign == 0 || o.sign == 0) return BigInt(0);
    BigInt r;
    r.sign = sign * o.sign;
    r.limbs.assign(limbs.size() + o.limbs.size(), 0);
    for (size_t i = 0; i < limbs.size(); ++i) {
      uint64_t carry = 0;
      for (size_t j = 0; j < o.limbs.size(); ++j) {
        uint64_t cur = r.limbs[i + j] + carry +
                       static_cast<uint64_t>(limbs[i]) * static_cast<uint64_t>(o.limbs[j]);
        r.limbs[i + j] = static_cast<uint32_t>(cur % BASE);
        carry = cur / BASE;
      }
      size_t pos = i + o.limbs.size();
      while (carry > 0) {
        uint64_t cur = r.limbs[pos] + carry;
        r.limbs[pos] = static_cast<uint32_t>(cur % BASE);
        carry = cur / BASE;
        ++pos;
      }
    }
    r.trim();
    return r;
  }

  BigInt div_exact_u32(uint32_t d) const {
    if (d == 0) fail("division by zero");
    if (sign == 0) return BigInt(0);
    BigInt q;
    q.sign = sign;
    q.limbs.resize(limbs.size(), 0);
    uint64_t rem = 0;
    for (size_t i = limbs.size(); i-- > 0;) {
      uint64_t cur = rem * BASE + limbs[i];
      q.limbs[i] = static_cast<uint32_t>(cur / d);
      rem = cur % d;
    }
    if (rem != 0) fail("non-exact u32 division in cleared denominator integral");
    q.trim();
    return q;
  }
};

uint64_t fact_small(int n) {
  if (n < 0 || n > 20) fail("factorial out of range");
  uint64_t r = 1;
  for (int i = 2; i <= n; ++i) r *= static_cast<uint64_t>(i);
  return r;
}

// Enumerate all set partitions of {0, ..., R-1} recursively (independent of Python DP!):
void enum_partitions(int idx, int R, std::vector<std::vector<int>>& blocks,
                     std::vector<std::vector<std::vector<int>>>& out) {
  if (idx == R) {
    out.push_back(blocks);
    return;
  }
  for (size_t b = 0; b < blocks.size(); ++b) {
    blocks[b].push_back(idx);
    enum_partitions(idx + 1, R, blocks, out);
    blocks[b].pop_back();
  }
  blocks.push_back({idx});
  enum_partitions(idx + 1, R, blocks, out);
  blocks.pop_back();
}

// Compute exact (P_common * m! * int_{R_m} (prod_{r in modes} S_r) * (1 - S_m)^beta)
// where P_common = prod_{d=1}^{MAX_D} (k_top + d), for m in {k_top, k_top - 1}:
// Note: when m == k_top: m! / (k_top + s)! = 1 / prod_{d=1}^s (k_top + d).
// When m == k_top - 1 (multiplied by k_top): k_top * (k_top - 1)! / (k_top - 1 + s)!
//   = k_top! / (k_top + s - 1)! = 1 / prod_{d=1}^{s - 1} (k_top + d)  (for s >= 1)!!
BigInt integral_scaled(int k_top, bool is_km1_times_k, const std::vector<int>& modes, int beta,
                       const BigInt& P_common, int MAX_D) {
  int m = is_km1_times_k ? (k_top - 1) : k_top;
  int R = static_cast<int>(modes.size());
  std::vector<std::vector<int>> cur;
  std::vector<std::vector<std::vector<int>>> parts;
  enum_partitions(0, R, cur, parts);

  BigInt total(0);
  for (const auto& blks : parts) {
    int p = static_cast<int>(blks.size());
    if (p > m) continue;
    BigInt ffact(1);
    for (int j = 0; j < p; ++j) ffact = ffact * BigInt(m - j);

    BigInt num = ffact * BigInt(static_cast<int64_t>(fact_small(beta)));
    int sum_e = 0;
    for (const auto& b : blks) {
      int e = 0;
      for (int idx : b) e += modes[idx];
      sum_e += e;
      num = num * BigInt(static_cast<int64_t>(fact_small(e)));
    }
    int shift = is_km1_times_k ? (beta + sum_e - 1) : (beta + sum_e);
    if (shift < 0 || shift > MAX_D) fail("shift outside cleared denominator range");
    BigInt quot = P_common;
    for (int d = 1; d <= shift; ++d) {
      quot = quot.div_exact_u32(static_cast<uint32_t>(k_top + d));
    }
    total = total + (num * quot);
  }
  return total;
}

struct MargTerm {
  int l_deg;
  std::vector<int> rem;
  int64_t num_40320;  // exact coefficient multiplied by 8! = 40320
};

std::vector<MargTerm> expand_marginal(int a, const std::vector<int>& modes) {
  struct PolyItem {
    int upow;
    std::vector<int> rem;
  };
  std::vector<PolyItem> poly = {{0, {}}};
  for (int r : modes) {
    std::vector<PolyItem> nxt;
    for (const auto& it : poly) {
      auto rem1 = it.rem;
      rem1.push_back(r);
      nxt.push_back({it.upow, rem1});
      nxt.push_back({it.upow + r, it.rem});
    }
    poly = std::move(nxt);
  }
  constexpr uint64_t F8 = 40320ULL;
  std::vector<MargTerm> out;
  for (const auto& it : poly) {
    int p = a + it.upow + 1;
    if (p > 8) fail("marginal degree > 8");
    uint64_t num = F8 * fact_small(a) * fact_small(it.upow);
    uint64_t den = fact_small(p);
    if (num % den != 0) fail("40320 did not clear marginal beta denominator");
    out.push_back({p, it.rem, static_cast<int64_t>(num / den)});
  }
  return out;
}

void compute_scaled_IJ(int k, const std::vector<std::pair<int, std::vector<int>>>& basis,
                       const std::vector<int64_t>& coeffs, BigInt& I_out, BigInt& kJ0_out,
                       BigInt& Scale_out) {
  constexpr int MAX_D = 20;
  constexpr int64_t F8_SQ = 40320LL * 40320LL;
  BigInt P_common(1);
  for (int d = 1; d <= MAX_D; ++d) P_common = P_common * BigInt(k + d);
  // Scale_out = k! * F8_SQ * P_common (times coeff_den^2 when coeffs are numerators)
  Scale_out = P_common * BigInt(F8_SQ);

  size_t B = basis.size();
  std::vector<std::vector<MargTerm>> margs(B);
  for (size_t i = 0; i < B; ++i) margs[i] = expand_marginal(basis[i].first, basis[i].second);

  I_out = BigInt(0);
  kJ0_out = BigInt(0);
  for (size_t i = 0; i < B; ++i) {
    if (coeffs[i] == 0) continue;
    for (size_t j = i; j < B; ++j) {
      if (coeffs[j] == 0) continue;
      BigInt mult = BigInt(i == j ? 1 : 2) * BigInt(coeffs[i]) * BigInt(coeffs[j]);
      std::vector<int> m_ij = basis[i].second;
      m_ij.insert(m_ij.end(), basis[j].second.begin(), basis[j].second.end());
      BigInt iv = integral_scaled(k, false, m_ij, basis[i].first + basis[j].first, P_common, MAX_D) *
                  BigInt(F8_SQ);

      BigInt jv(0);
      for (const auto& mi : margs[i]) {
        for (const auto& mj : margs[j]) {
          std::vector<int> r_ij = mi.rem;
          r_ij.insert(r_ij.end(), mj.rem.begin(), mj.rem.end());
          BigInt sub = integral_scaled(k, true, r_ij, mi.l_deg + mj.l_deg, P_common, MAX_D);
          jv = jv + BigInt(mi.num_40320 * mj.num_40320) * sub;
        }
      }
      jv = jv * BigInt(k);  // second factor of k (first k absorbed into is_km1_times_k)
      I_out = I_out + mult * iv;
      kJ0_out = kJ0_out + mult * jv;
    }
  }
}

void run_k2_control() {
  std::vector<std::pair<int, std::vector<int>>> basis = {{1, {}}, {0, {2}}};
  std::vector<int64_t> coeffs = {1, 1};
  BigInt I_sc, kJ_sc, Sc;
  compute_scaled_IJ(2, basis, coeffs, I_sc, kJ_sc, Sc);
  // Remember I_sc = (2! * Scale) * I_2, so 180 * I_sc == 41 * (2 * Sc):
  BigInt two_Sc = Sc * BigInt(2);
  if (!(I_sc * BigInt(180) == two_Sc * BigInt(41))) {
    fail("CPP k=2 I_2 exact check failed");
  }
  if (!(kJ_sc * BigInt(315) == two_Sc * BigInt(97))) {
    fail("CPP k=2 2*J_0 exact check failed");
  }
  std::cout << "CPP K2 CONTROL PASSED: I_2=41/180, 2*J_0=97/315\n";
}

// Minimal deterministic parser for integer arrays in witness_tilted_simplex.json
std::vector<int64_t> extract_int_array_after(const std::string& text, size_t start_pos,
                                             const std::string& key) {
  size_t kp = text.find("\"" + key + "\"", start_pos);
  if (kp == std::string::npos) fail("missing key " + key);
  size_t lb = text.find('[', kp);
  size_t rb = text.find(']', lb);
  if (lb == std::string::npos || rb == std::string::npos) fail("malformed array for " + key);
  std::string body = text.substr(lb + 1, rb - lb - 1);
  for (char& ch : body) {
    if (ch == ',') ch = ' ';
  }
  std::istringstream iss(body);
  std::vector<int64_t> res;
  int64_t v = 0;
  while (iss >> v) res.push_back(v);
  return res;
}

int64_t extract_int_after(const std::string& text, size_t start_pos, const std::string& key) {
  size_t kp = text.find("\"" + key + "\"", start_pos);
  if (kp == std::string::npos) fail("missing key " + key);
  size_t col = text.find(':', kp);
  if (col == std::string::npos) fail("malformed int key " + key);
  std::istringstream iss(text.substr(col + 1));
  int64_t v = 0;
  if (!(iss >> v)) fail("failed reading int for " + key);
  return v;
}

}  // namespace

int main(int argc, char** argv) {
  bool small_k2 = false;
  bool tamper = false;
  bool force_w0 = false;
  std::string path;
  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--small-k2-control") {
      small_k2 = true;
    } else if (a == "--tamper-coeff") {
      tamper = true;
    } else if (a == "--force-untitled-w0") {
      force_w0 = true;
    } else {
      path = a;
    }
  }
  if (small_k2) {
    run_k2_control();
    return 0;
  }
  if (path.empty()) fail("missing witness JSON path");
  std::ifstream ifs(path);
  if (!ifs) fail("cannot open " + path);
  std::string json((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());

  // Fixed 19-term basis matching ContinuousTiltedSimplexFunctional.mkWitness19Terms
  // and verified against JSON basis array:
  std::vector<std::pair<int, std::vector<int>>> basis = {
      {0, {}},     {1, {}},     {2, {}},     {3, {}},     {4, {}},
      {5, {}},     {0, {2}},    {1, {2}},    {2, {2}},    {3, {2}},
      {4, {2}},    {0, {2, 2}}, {1, {2, 2}}, {2, {2, 2}}, {3, {2, 2}},
      {0, {3}},    {1, {3}},    {2, {3}},    {3, {3}}};

  size_t bpos = json.find("\"basis\"");
  if (bpos == std::string::npos) fail("missing basis section");
  size_t cur = bpos;
  for (size_t idx = 0; idx < basis.size(); ++idx) {
    int64_t cd = extract_int_after(json, cur, "collar_deg");
    auto ms = extract_int_array_after(json, cur, "modes");
    if (cd != basis[idx].first || ms.size() != basis[idx].second.size()) {
      fail("JSON basis mismatch against Lean mkWitness19Terms");
    }
    for (size_t m = 0; m < ms.size(); ++m) {
      if (ms[m] != basis[idx].second[m]) fail("JSON basis mode mismatch");
    }
    cur = json.find('}', json.find("\"modes\"", cur)) + 1;
  }

  int64_t Y_num = extract_int_after(json, 0, "Y_num");
  int64_t Y_den = extract_int_after(json, 0, "Y_den");
  int64_t q_num = extract_int_after(json, 0, "q_untitled_num");
  int64_t q_den = extract_int_after(json, 0, "q_untitled_den");
  int64_t g_num = force_w0 ? 1 : extract_int_after(json, 0, "gain_num");
  int64_t g_den = force_w0 ? 1 : extract_int_after(json, 0, "gain_den");

  size_t wpos = json.find("\"witnesses\"");
  if (wpos == std::string::npos) fail("missing witnesses section");
  size_t wcur = wpos;
  int checked = 0;
  for (int expected_k : {36, 35, 34}) {
    int64_t k = extract_int_after(json, wcur, "k");
    if (k != expected_k) fail("unexpected witness k order");
    int64_t t_num = extract_int_after(json, wcur, "target_M_num");
    int64_t t_den = extract_int_after(json, wcur, "target_M_den");
    int64_t f_num = extract_int_after(json, wcur, "excess_floor_num");
    int64_t f_den = extract_int_after(json, wcur, "excess_floor_den");
    auto coeffs = extract_int_array_after(json, wcur, "coeff_nums");
    if (coeffs.size() != 19) fail("expected 19 witness coefficients");
    if (tamper) coeffs[14] = -coeffs[14];

    BigInt I_sc, kJ_sc, Sc;
    compute_scaled_IJ(static_cast<int>(k), basis, coeffs, I_sc, kJ_sc, Sc);
    if (!(I_sc > BigInt(0))) fail("I_k <= 0");
    if (!(kJ_sc * BigInt(t_den) > I_sc * BigInt(t_num))) {
      fail("Rayleigh inequality k * J_0 > target_M * I_k failed");
    }

    // Check excess: (Y_num/Y_den)*kJ_sc - (1 - (g_num*q_num)/(g_den*q_den))*I_sc > (f_num/f_den)*I_sc
    // Multiply through by Y_den * g_den * q_den * f_den (> 0):
    BigInt D_all = BigInt(Y_den) * BigInt(g_den) * BigInt(q_den) * BigInt(f_den);
    BigInt lhs = BigInt(Y_num) * BigInt(g_den * q_den * f_den) * kJ_sc -
                 BigInt(Y_den * f_den) * BigInt(g_den * q_den - g_num * q_num) * I_sc;
    BigInt rhs = BigInt(f_num) * BigInt(Y_den * g_den * q_den) * I_sc;
    if (!(D_all > BigInt(0)) || !(lhs > rhs)) {
      fail("continuous tilted excess inequality failed");
    }
    wcur = json.find(']', json.find("\"coeff_nums\"", wcur)) + 1;
    ++checked;
  }
  if (checked != 3) fail("did not verify all 3 witnesses");
  std::cout << "CPP TILTED SIMPLEX CERTIFIED: k in {36, 35, 34} ALL PASSED\n";
  return 0;
}
