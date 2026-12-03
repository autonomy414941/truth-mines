// cert_tests.cpp: small exact checks for markov_cert.hpp.
//
// Every case uses W <= 9 for column primitives and W <= 7 for sweeps, and the
// whole run is light. The `ref` namespace re-implements the chain directly on
// a 3 x W grid with memoised recursion, and solves the stationary law of that
// grid chain in exact integers (`exact` namespace); it shares no code with the
// solver beyond the scale constant and the Rounding enum.

#include "markov_cert.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <compare>
#include <cstdint>
#include <exception>
#include <initializer_list>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

int failures = 0;
int checks = 0;

void expect(bool ok, const char* what, const char* file, int line) {
  ++checks;
  if (!ok) {
    ++failures;
    std::cerr << file << ':' << line << ": check failed: " << what << '\n';
  }
}

void expectEq(long long a, long long b, const char* ea, const char* eb, const char* file, int line) {
  ++checks;
  if (a != b) {
    ++failures;
    std::cerr << file << ':' << line << ": " << ea << " == " << eb << " failed: " << a << " != " << b << '\n';
  }
}

#define CHECK(cond) expect((cond), #cond, __FILE__, __LINE__)
#define CHECK_EQ(a, b) expectEq(static_cast<long long>(a), static_cast<long long>(b), #a, #b, __FILE__, __LINE__)

using mcert::Mask;
using mcert::Rounding;
using mcert::Value;
constexpr long long S = static_cast<long long>(mcert::kScale);
constexpr Rounding kRoundings[] = {Rounding::Up, Rounding::Down};

Mask rows(std::initializer_list<int> list) {
  Mask m = 0;
  for (int r : list) m |= Mask{1} << r;
  return m;
}

const char* name(Rounding r) { return r == Rounding::Up ? "up" : "down"; }

// ---------------------------------------------------------------------------
// Exact integer arithmetic

namespace exact {

// Signed integer of any size, with just the operations exact elimination
// needs. The magnitude is little-endian base 2^32 without leading zero limbs,
// so zero is the empty magnitude and is never negative.
class BigInt {
 public:
  BigInt() = default;
  BigInt(long long v) : negative_(v < 0) {  // implicit, so small integers mix with BigInt
    std::uint64_t a = v < 0 ? 0 - static_cast<std::uint64_t>(v) : static_cast<std::uint64_t>(v);
    for (; a != 0; a >>= 32) mag_.push_back(static_cast<std::uint32_t>(a));
  }

  bool isZero() const { return mag_.empty(); }
  int sign() const { return isZero() ? 0 : negative_ ? -1 : 1; }

  BigInt operator-() const { return make(mag_, !negative_); }

  friend BigInt operator+(const BigInt& a, const BigInt& b) {
    if (a.negative_ == b.negative_) return make(addMag(a.mag_, b.mag_), a.negative_);
    if (compareMag(a.mag_, b.mag_) >= 0) return make(subMag(a.mag_, b.mag_), a.negative_);
    return make(subMag(b.mag_, a.mag_), b.negative_);
  }
  friend BigInt operator-(const BigInt& a, const BigInt& b) { return a + -b; }
  friend BigInt operator*(const BigInt& a, const BigInt& b) {
    return make(mulMag(a.mag_, b.mag_), a.negative_ != b.negative_);
  }
  // a / b when b divides a; throws std::logic_error otherwise.
  friend BigInt divExact(const BigInt& a, const BigInt& b) {
    return make(divExactMag(a.mag_, b.mag_), a.negative_ != b.negative_);
  }
  friend bool operator==(const BigInt& a, const BigInt& b) { return compare(a, b) == 0; }
  friend std::strong_ordering operator<=>(const BigInt& a, const BigInt& b) { return compare(a, b) <=> 0; }

 private:
  using Limbs = std::vector<std::uint32_t>;

  static BigInt make(Limbs mag, bool negative) {
    while (!mag.empty() && mag.back() == 0) mag.pop_back();
    BigInt r;
    r.negative_ = negative && !mag.empty();
    r.mag_ = std::move(mag);
    return r;
  }

  static int compareMag(const Limbs& a, const Limbs& b) {
    if (a.size() != b.size()) return a.size() < b.size() ? -1 : 1;
    for (std::size_t i = a.size(); i-- > 0;)
      if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
  }

  static int compare(const BigInt& a, const BigInt& b) {
    if (a.negative_ != b.negative_) return a.negative_ ? -1 : 1;
    const int c = compareMag(a.mag_, b.mag_);
    return a.negative_ ? -c : c;
  }

  static Limbs addMag(const Limbs& a, const Limbs& b) {
    const Limbs& longer = a.size() >= b.size() ? a : b;
    const Limbs& shorter = a.size() >= b.size() ? b : a;
    Limbs out(longer.size() + 1, 0);
    std::uint64_t carry = 0;
    for (std::size_t i = 0; i < longer.size(); ++i) {
      const std::uint64_t sum =
          std::uint64_t{longer[i]} + (i < shorter.size() ? std::uint64_t{shorter[i]} : std::uint64_t{0}) + carry;
      out[i] = static_cast<std::uint32_t>(sum);
      carry = sum >> 32;
    }
    out[longer.size()] = static_cast<std::uint32_t>(carry);
    return out;
  }

  // a - b for a >= b.
  static Limbs subMag(const Limbs& a, const Limbs& b) {
    Limbs out(a.size(), 0);
    std::uint64_t borrow = 0;
    for (std::size_t i = 0; i < a.size(); ++i) {
      const std::uint64_t take = (i < b.size() ? std::uint64_t{b[i]} : std::uint64_t{0}) + borrow;
      out[i] = static_cast<std::uint32_t>(std::uint64_t{a[i]} - take);
      borrow = std::uint64_t{a[i]} < take ? 1u : 0u;
    }
    return out;
  }

  static Limbs mulMag(const Limbs& a, const Limbs& b) {
    if (a.empty() || b.empty()) return {};
    Limbs out(a.size() + b.size(), 0);
    for (std::size_t i = 0; i < a.size(); ++i) {
      std::uint64_t carry = 0;
      for (std::size_t j = 0; j < b.size(); ++j) {
        const std::uint64_t cur = std::uint64_t{out[i + j]} + std::uint64_t{a[i]} * b[j] + carry;
        out[i + j] = static_cast<std::uint32_t>(cur);
        carry = cur >> 32;
      }
      out[i + b.size()] = static_cast<std::uint32_t>(carry);
    }
    return out;
  }

  static std::size_t trailingZeroBits(const Limbs& v) {  // v != 0
    std::size_t i = 0;
    while (v[i] == 0) ++i;
    return 32 * i + static_cast<std::size_t>(std::countr_zero(v[i]));
  }

  static Limbs shiftRight(const Limbs& v, std::size_t bits) {
    const std::size_t whole = bits / 32;
    const std::size_t rest = bits % 32;
    Limbs out;
    for (std::size_t i = whole; i < v.size(); ++i) {
      std::uint64_t word = v[i];
      if (i + 1 < v.size()) word |= std::uint64_t{v[i + 1]} << 32;
      out.push_back(static_cast<std::uint32_t>(word >> rest));
    }
    while (!out.empty() && out.back() == 0) out.pop_back();
    return out;
  }

  // Hensel division: quotient limbs come from the low end, each one chosen to
  // clear the lowest remaining limb of the dividend. A non-zero remainder, or
  // a step that would go negative, means b does not divide a.
  static Limbs divExactMag(const Limbs& dividend, const Limbs& divisor) {
    if (divisor.empty()) throw std::logic_error("exact division by zero");
    if (dividend.empty()) return {};
    const std::size_t twos = trailingZeroBits(divisor);
    if (trailingZeroBits(dividend) < twos) throw std::logic_error("inexact division");
    Limbs a = shiftRight(dividend, twos);
    const Limbs b = shiftRight(divisor, twos);  // odd
    if (a.size() < b.size()) throw std::logic_error("inexact division");
    // inverse * b[0] == 1 mod 2^32; each Newton step doubles the correct low bits (3, 6, 12, 24, 48).
    std::uint32_t inverse = b[0];
    for (int step = 0; step < 4; ++step) inverse *= 2u - b[0] * inverse;
    Limbs q(a.size() - b.size() + 1, 0);
    for (std::size_t i = 0; i < q.size(); ++i) {
      const std::uint32_t digit = a[i] * inverse;
      q[i] = digit;
      std::uint64_t carry = 0;
      std::uint64_t borrow = 0;
      for (std::size_t j = 0; j < b.size() || carry != 0 || borrow != 0; ++j) {
        if (i + j >= a.size()) throw std::logic_error("inexact division");
        const std::uint64_t product = (j < b.size() ? std::uint64_t{digit} * b[j] : std::uint64_t{0}) + carry;
        carry = product >> 32;
        const std::uint64_t take = (product & 0xffffffffu) + borrow;
        const std::uint64_t limb = a[i + j];
        a[i + j] = static_cast<std::uint32_t>(limb - take);
        borrow = limb < take ? 1u : 0u;
      }
    }
    for (std::uint32_t limb : a)
      if (limb != 0) throw std::logic_error("inexact division");
    return q;
  }

  bool negative_ = false;
  Limbs mag_;
};

// x = numerators / denominator solves A x = b.
struct CramerSolution {
  std::vector<BigInt> numerators;
  BigInt denominator;  // +-det(A), non-zero
};

// Fraction-free Gaussian elimination (Bareiss) on the n x (n + 1) matrix
// [A | b]. After step k every remaining entry is a minor of order k + 1 of
// the input, so every division is exact. Returns nothing if A is singular.
std::optional<CramerSolution> solveExactly(std::vector<std::vector<BigInt>> a) {
  const std::size_t n = a.size();
  if (n == 0) return std::nullopt;
  BigInt previous = 1;
  for (std::size_t k = 0; k < n; ++k) {
    std::size_t pivot = k;
    while (pivot < n && a[pivot][k].isZero()) ++pivot;
    if (pivot == n) return std::nullopt;
    std::swap(a[k], a[pivot]);
    for (std::size_t i = k + 1; i < n; ++i) {
      for (std::size_t j = k + 1; j <= n; ++j) {
        if (a[i][j].isZero() && (a[i][k].isZero() || a[k][j].isZero())) continue;  // stays zero
        a[i][j] = divExact(a[k][k] * a[i][j] - a[i][k] * a[k][j], previous);
      }
      a[i][k] = 0;
    }
    previous = a[k][k];
  }
  // Back substitution scaled by D = a[n-1][n-1] = +-det(A): D x[i] is an
  // integer by Cramer's rule, so each division is exact again.
  CramerSolution s{std::vector<BigInt>(n), a[n - 1][n - 1]};
  for (std::size_t i = n; i-- > 0;) {
    BigInt rest = s.denominator * a[i][n];
    for (std::size_t j = i + 1; j < n; ++j) rest = rest - a[i][j] * s.numerators[j];
    s.numerators[i] = divExact(rest, a[i][i]);
  }
  return s;
}

// Largest integer c with c * den <= num, for num >= 0, den > 0 and c < 2^62.
long long floorRatio(const BigInt& num, const BigInt& den) {
  if (num.sign() < 0 || den.sign() <= 0) throw std::invalid_argument("floorRatio needs num >= 0 and den > 0");
  long long low = 0;          // low * den <= num
  long long high = 1LL << 62;  // high * den > num
  if (BigInt(high) * den <= num) throw std::overflow_error("floorRatio result does not fit");
  while (high - low > 1) {
    const long long mid = low + (high - low) / 2;
    if (BigInt(mid) * den <= num)
      low = mid;
    else
      high = mid;
  }
  return low;
}

// Smallest integer c with c * den >= num, under the same conditions.
long long ceilRatio(const BigInt& num, const BigInt& den) {
  const long long c = floorRatio(num, den);
  return BigInt(c) * den == num ? c : c + 1;
}

}  // namespace exact

// ---------------------------------------------------------------------------
// Reference model

namespace ref {

using Column = std::uint32_t;
using EpochState = std::pair<Column, Column>;  // (M, R)
using EpochTable = std::map<EpochState, std::uint64_t>;

// col[0] is the front (x), col[1] the middle (x-1), col[2] the rear (x-2).
struct Grid {
  std::array<Column, 3> col;
};

struct Model {
  int W;
  std::array<int, 3> cap;

  int centre() const { return W / 2; }

  bool occupied(const Grid& g, int col, int row) const {
    if (col < 0 || col > 2 || row < 0 || row >= W) return false;
    return ((g.col[static_cast<std::size_t>(col)] >> row) & 1u) != 0;
  }

  int runs(Column m) const {
    int count = 0;
    bool previous = false;
    for (int r = 0; r < W; ++r) {
      const bool current = ((m >> r) & 1u) != 0;
      if (current && !previous) ++count;
      previous = current;
    }
    return count;
  }

  bool holdsCentre(Column m) const { return ((m >> centre()) & 1u) != 0; }

  bool legal(const Grid& g) const {
    return holdsCentre(g.col[0]) && holdsCentre(g.col[1]) && runs(g.col[0]) <= cap[0] && runs(g.col[1]) <= cap[1] &&
           runs(g.col[2]) <= cap[2];
  }

  // Old row r becomes row r - exitRow + centre; rows outside the window vanish.
  Column shift(Column m, int exitRow) const {
    Column out = 0;
    for (int r = 0; r < W; ++r) {
      if (((m >> r) & 1u) == 0) continue;
      const int moved = r - exitRow + centre();
      if (moved >= 0 && moved < W) out |= Column{1} << moved;
    }
    return out;
  }

  Column trim(Column m, int keep) const {
    struct Piece {
      int start;
      int length;
      bool taken;
    };
    std::vector<Piece> pieces;  // increasing start row
    for (int r = 0; r < W;) {
      if (((m >> r) & 1u) == 0) {
        ++r;
        continue;
      }
      Piece p{r, 0, false};
      while (r < W && ((m >> r) & 1u) != 0) {
        ++p.length;
        ++r;
      }
      pieces.push_back(p);
    }
    Column out = 0;
    int kept = 0;
    auto take = [&](Piece& p) {
      p.taken = true;
      ++kept;
      for (int k = 0; k < p.length; ++k) out |= Column{1} << (p.start + k);
    };
    for (Piece& p : pieces)
      if (p.start <= centre() && centre() < p.start + p.length) take(p);
    while (kept < keep) {
      Piece* best = nullptr;
      for (Piece& p : pieces)  // strict '>' keeps the lowest start among equal lengths
        if (!p.taken && (best == nullptr || p.length > best->length)) best = &p;
      if (best == nullptr) break;
      take(*best);
    }
    return out;
  }

  Grid epochStart(const EpochState& s) const { return Grid{{Column{1} << centre(), s.first, s.second}}; }

  // Next epoch state after the front cell in `row` exits east.
  EpochState exitTo(const Grid& g, int row) const {
    return {trim(shift(g.col[0], row), cap[1]), trim(shift(g.col[1], row), cap[2])};
  }
};

std::vector<EpochState> epochStates(const Model& model) {
  std::vector<EpochState> out;
  const Column limit = Column{1} << model.W;
  for (Column m = 0; m < limit; ++m) {
    if (!model.holdsCentre(m) || model.runs(m) > model.cap[1]) continue;
    for (Column r = 0; r < limit; ++r)
      if (model.runs(r) <= model.cap[2]) out.push_back({m, r});
  }
  return out;
}

std::uint64_t countTransient(const Model& model) {
  std::uint64_t n = 0;
  const Column limit = Column{1} << model.W;
  for (Column f = 0; f < limit; ++f)
    for (Column m = 0; m < limit; ++m)
      for (Column r = 0; r < limit; ++r)
        if (model.legal(Grid{{f, m, r}})) ++n;
  return n;
}

// Calls visit(rate, successor grid) for every allowed infection edge bundle.
template <class Visit>
void forEachInfection(const Model& model, const Grid& g, Visit visit) {
  for (int col = 0; col < 3; ++col) {
    for (int row = 0; row < model.W; ++row) {
      if (model.occupied(g, col, row)) continue;
      const int rate = model.occupied(g, col, row - 1) + model.occupied(g, col, row + 1) +
                       model.occupied(g, col - 1, row) + model.occupied(g, col + 1, row);
      if (rate == 0) continue;
      Grid after = g;
      after.col[static_cast<std::size_t>(col)] |= Column{1} << row;
      if (model.runs(after.col[static_cast<std::size_t>(col)]) > model.cap[static_cast<std::size_t>(col)]) continue;
      visit(rate, after);
    }
  }
}

std::uint64_t key(const Grid& g) {
  return std::uint64_t{g.col[0]} | (std::uint64_t{g.col[1]} << 21) | (std::uint64_t{g.col[2]} << 42);
}

// Integer certificate recursion with explicit rounding.
class Evaluator {
 public:
  Evaluator(const Model& model, Rounding rounding, const EpochTable& h) : model_(model), rounding_(rounding), h_(h) {}

  std::uint64_t value(const Grid& g) {
    if (const auto it = memo_.find(key(g)); it != memo_.end()) return it->second;
    std::uint64_t numerator = mcert::kScale;
    std::uint64_t edges = 0;
    forEachInfection(model_, g, [&](int rate, const Grid& after) {
      numerator += static_cast<std::uint64_t>(rate) * value(after);
      edges += static_cast<std::uint64_t>(rate);
    });
    for (int row = 0; row < model_.W; ++row) {
      if (!model_.occupied(g, 0, row)) continue;
      numerator += h_.at(model_.exitTo(g, row));
      edges += 1;
    }
    const std::uint64_t v = rounding_ == Rounding::Up ? (numerator + edges - 1) / edges : numerator / edges;
    memo_.emplace(key(g), v);
    return v;
  }

 private:
  Model model_;
  Rounding rounding_;
  const EpochTable& h_;
  std::unordered_map<std::uint64_t, std::uint64_t> memo_;
};

EpochTable sweep(const Model& model, Rounding rounding, const EpochTable& h) {
  Evaluator evaluator(model, rounding, h);
  EpochTable U;
  for (const EpochState& s : epochStates(model)) U[s] = evaluator.value(model.epochStart(s));
  return U;
}

// Stationary law of the grid chain itself (not of the epoch chain), in exact
// integers.
struct StationaryLaw {
  std::vector<Grid> states;                       // every legal grid
  std::vector<std::vector<long long>> generator;  // Q(x, y): jump rate x -> y off the diagonal; rows sum to 0
  std::vector<exact::BigInt> weight;              // mu(x) = weight[x] / total
  exact::BigInt total;                            // > 0
};

// Every infection edge bundle and every exit is a jump at its rate. An exit
// jumps to the next epoch start ({c}, M', R'); one that lands on the same grid
// leaves Q unchanged. Solves mu Q = 0 with the last balance equation (implied
// by the others, as the rows of Q sum to 0) replaced by sum_x mu(x) = 1.
// Returns nothing if that system is singular, i.e. the stationary law is not
// unique.
std::optional<StationaryLaw> stationaryLaw(const Model& model) {
  StationaryLaw law;
  const Column limit = Column{1} << model.W;
  for (Column f = 0; f < limit; ++f)
    for (Column m = 0; m < limit; ++m)
      for (Column r = 0; r < limit; ++r)
        if (model.legal(Grid{{f, m, r}})) law.states.push_back(Grid{{f, m, r}});
  const std::size_t n = law.states.size();
  if (n == 0) return std::nullopt;
  std::unordered_map<std::uint64_t, std::size_t> index;
  for (std::size_t x = 0; x < n; ++x) index.emplace(key(law.states[x]), x);

  law.generator.assign(n, std::vector<long long>(n, 0));
  for (std::size_t x = 0; x < n; ++x) {
    const Grid& g = law.states[x];
    std::vector<long long>& row = law.generator[x];
    auto jump = [&](long long rate, const Grid& to) {
      row[index.at(key(to))] += rate;
      row[x] -= rate;
    };
    forEachInfection(model, g, [&](int rate, const Grid& after) { jump(rate, after); });
    for (int y = 0; y < model.W; ++y)
      if (model.occupied(g, 0, y)) jump(1, model.epochStart(model.exitTo(g, y)));
  }

  std::vector<std::vector<exact::BigInt>> system(n, std::vector<exact::BigInt>(n + 1));
  for (std::size_t y = 0; y + 1 < n; ++y)
    for (std::size_t x = 0; x < n; ++x) system[y][x] = law.generator[x][y];
  for (std::size_t x = 0; x <= n; ++x) system[n - 1][x] = 1;
  std::optional<exact::CramerSolution> solution = exact::solveExactly(std::move(system));
  if (!solution) return std::nullopt;
  law.weight = std::move(solution->numerators);
  law.total = std::move(solution->denominator);
  if (law.total.sign() < 0) {
    law.total = -law.total;
    for (exact::BigInt& w : law.weight) w = -w;
  }
  return law;
}

}  // namespace ref

// ---------------------------------------------------------------------------
// Tests

void testColumnPrimitives() {
  CHECK_EQ(mcert::runCount(0), 0);
  CHECK_EQ(mcert::runCount(rows({0})), 1);
  CHECK_EQ(mcert::runCount(rows({0, 2})), 2);
  CHECK_EQ(mcert::runCount(rows({1, 2, 4, 5})), 2);
  CHECK_EQ(mcert::runCount(rows({0, 2, 4, 6})), 4);

  // W = 5, centre row 2.
  CHECK_EQ(mcert::recenter(rows({0, 1, 4}), 0, 5), rows({2, 3}));
  CHECK_EQ(mcert::recenter(rows({0, 1, 4}), 4, 5), rows({2}));
  CHECK_EQ(mcert::recenter(rows({0, 1, 4}), 2, 5), rows({0, 1, 4}));

  // W = 9, centre row 4. Runs [0,1], [3,4] (holds the centre), [6], [8].
  const Mask m = rows({0, 1, 3, 4, 6, 8});
  CHECK_EQ(mcert::trimToCap(m, 1, 9), rows({3, 4}));
  CHECK_EQ(mcert::trimToCap(m, 2, 9), rows({0, 1, 3, 4}));
  CHECK_EQ(mcert::trimToCap(m, 3, 9), rows({0, 1, 3, 4, 6}));
  CHECK_EQ(mcert::trimToCap(m, 4, 9), m);
  // The centre run is kept first even when shorter; equal lengths keep the lowest row.
  CHECK_EQ(mcert::trimToCap(rows({0, 1, 2, 4, 6, 7, 8}), 1, 9), rows({4}));
  CHECK_EQ(mcert::trimToCap(rows({0, 1, 2, 4, 6, 7, 8}), 2, 9), rows({0, 1, 2, 4}));
  // Without a centre run: longest first, then lowest row.
  CHECK_EQ(mcert::trimToCap(rows({0, 6, 7}), 1, 9), rows({6, 7}));
  CHECK_EQ(mcert::trimToCap(rows({0, 1, 6, 7}), 1, 9), rows({0, 1}));

  // Exhaustive agreement with the reference on W = 9.
  const ref::Model model{9, {1, 1, 1}};
  int disagreements = 0;
  for (Mask mask = 0; mask < (Mask{1} << 9); ++mask) {
    if (mcert::runCount(mask) != model.runs(mask)) ++disagreements;
    for (int cap = 1; cap <= 5; ++cap)
      if (mcert::trimToCap(mask, cap, 9) != model.trim(mask, cap)) ++disagreements;
    for (int y = 0; y < 9; ++y)
      if (mcert::recenter(mask, y, 9) != model.shift(mask, y)) ++disagreements;
  }
  CHECK_EQ(disagreements, 0);
}

void testRejectsBadParameters() {
  for (const mcert::Params p : {mcert::Params{2, 1, 1, 1}, mcert::Params{0, 1, 1, 1}, mcert::Params{3, 0, 1, 1},
                                mcert::Params{3, 1, 1, 0}, mcert::Params{mcert::kMaxWidth + 2, 1, 1, 1}}) {
    bool threw = false;
    try {
      mcert::Certificate cert(p);
    } catch (const std::invalid_argument&) {
      threw = true;
    }
    CHECK(threw);
  }
}

void testEpochIndexRoundTrip() {
  mcert::Certificate cert({5, 2, 2, 1});
  int bad = 0;
  for (std::uint64_t e = 0; e < cert.epochRows(); ++e)
    if (cert.epochIndex(cert.epochMiddle(e), cert.epochRear(e)) != e) ++bad;
  CHECK_EQ(bad, 0);
  bool threw = false;
  try {
    (void)cert.epochIndex(rows({0}), 0);  // M without the centre row
  } catch (const std::out_of_range&) {
    threw = true;
  }
  CHECK(threw);
}

// W = 1: F stays {0} and exits at rate 1, so every epoch lasts Exp(1) and the
// mean epoch duration is exactly 1. No rounding happens on either side.
void testWidthOneIsExactlyOne() {
  for (const std::array<int, 3>& caps : {std::array<int, 3>{1, 1, 1}, std::array<int, 3>{3, 3, 2}}) {
    mcert::Certificate cert({1, caps[0], caps[1], caps[2]});
    CHECK_EQ(cert.transientRows(), 2);
    CHECK_EQ(cert.epochRows(), 2);
    for (Rounding rounding : kRoundings) {
      std::vector<Value> h(cert.epochRows(), 0), U;
      mcert::ResidualSummary s;
      for (int it = 0; it < 4; ++it) {
        CHECK_EQ(cert.sweep(h, U, rounding), 2);
        s = mcert::summarize(U, h);
        CHECK_EQ(s.minResidual, S);
        CHECK_EQ(s.maxResidual, S);
        mcert::updatePotential(U, s.minU, h);
        CHECK(h == std::vector<Value>(2, 0));
      }
      if (rounding == Rounding::Up) {
        CHECK(s.maxResidual <= S);         // claim 1.000000 is certified
        CHECK(!(s.maxResidual <= S - 1));  // claim 0.999999 is not certified
      } else {
        CHECK(s.minResidual > S - 1);  // negative control: claim 0.999999 is refuted
        CHECK(!(s.minResidual > S));   // claim 1.000000 is not refuted
      }
    }
  }
}

// W = 3, centre row 1, h = 0, epoch state M = R = {0,1,2}. Infections only
// fill F, each empty F row at rate 2 (one F neighbour plus the M cell), and
// exits go at rate |F|:
//   T({0,1,2}) = 1/3, T({0,1}) = (1 + 2/3) / 4 = 5/12, T({1}) = (1 + 4 * 5/12) / 5 = 8/15.
//   up:   333334 -> ceil(1666668 / 4) = 416667 -> ceil(2666668 / 5) = 533334
//   down: 333333 -> floor(1666666 / 4) = 416666 -> floor(2666664 / 5) = 533332
void testHandComputedFirstSweep() {
  for (const std::array<int, 3>& caps : {std::array<int, 3>{1, 1, 1}, std::array<int, 3>{3, 3, 2}}) {
    mcert::Certificate cert({3, caps[0], caps[1], caps[2]});
    const std::uint64_t e = cert.epochIndex(rows({0, 1, 2}), rows({0, 1, 2}));
    std::vector<Value> h(cert.epochRows(), 0), U;
    cert.sweep(h, U, Rounding::Up);
    CHECK_EQ(U[e], 533334);
    cert.sweep(h, U, Rounding::Down);
    CHECK_EQ(U[e], 533332);
  }
}

struct Case {
  int W, A, B, C;
};

void testSolverMatchesReference() {
  const Case cases[] = {{1, 1, 1, 1}, {3, 1, 1, 1}, {3, 2, 2, 2}, {3, 1, 2, 1}, {3, 2, 1, 2}, {5, 1, 1, 1},
                        {5, 2, 2, 1}, {5, 3, 3, 1}, {5, 3, 3, 2}, {5, 1, 1, 2}, {7, 1, 1, 1}, {7, 3, 3, 1}};
  for (const Case& c : cases) {
    const ref::Model model{c.W, {c.A, c.B, c.C}};
    mcert::Certificate cert({c.W, c.A, c.B, c.C});
    const std::vector<ref::EpochState> states = ref::epochStates(model);
    CHECK_EQ(cert.epochRows(), states.size());
    CHECK_EQ(cert.transientRows(), ref::countTransient(model));
    for (Rounding rounding : kRoundings) {
      std::vector<Value> h(cert.epochRows(), 0), U;
      ref::EpochTable refH;
      for (const ref::EpochState& s : states) refH[s] = 0;
      for (int it = 1; it <= 3; ++it) {
        CHECK_EQ(cert.sweep(h, U, rounding), cert.transientRows());
        const ref::EpochTable refU = ref::sweep(model, rounding, refH);
        int mismatches = 0;
        std::uint64_t refMin = std::numeric_limits<std::uint64_t>::max();
        for (const auto& [state, value] : refU) {
          if (U[cert.epochIndex(state.first, state.second)] != value) ++mismatches;
          refMin = std::min(refMin, value);
        }
        CHECK_EQ(mismatches, 0);
        if (mismatches != 0)
          std::cerr << "  case W=" << c.W << " A=" << c.A << " B=" << c.B << " C=" << c.C
                    << " rounding=" << name(rounding) << " iteration=" << it << '\n';
        const mcert::ResidualSummary s = mcert::summarize(U, h);
        mcert::updatePotential(U, s.minU, h);
        for (auto& [state, value] : refH) value = refU.at(state) - refMin;
      }
    }
  }
}

// The long-run mean epoch duration g of tiny chains is an exact fraction.
// Epochs end at long-run rate sum_x mu(x) |F(x)| = 1 / g, where mu is the
// stationary law of the grid chain from ref::stationaryLaw. This route uses
// neither the epoch decomposition nor any Bellman recursion, and every
// comparison below is exact integer arithmetic.
//
// Each iteration's bound holds on its own, so S g lies between the downward
// min_residual and the upward max_residual of every iteration. A claim 1%
// below g is a negative control: the floor certificate must refute it and the
// ceiling certificate must never certify it. A claim 1% above g is a positive
// control: the ceiling certificate must certify it.
void testCertifiedIntervalContainsExactMean() {
  using exact::BigInt;
  const Case cases[] = {{3, 1, 1, 1}, {3, 2, 2, 2}, {3, 1, 2, 1}};
  for (const Case& c : cases) {
    const int failuresBefore = failures;
    const ref::Model model{c.W, {c.A, c.B, c.C}};
    std::optional<ref::StationaryLaw> law;
    try {
      law = ref::stationaryLaw(model);
    } catch (const std::exception& e) {
      expect(false, e.what(), __FILE__, __LINE__);
      continue;
    }
    CHECK(law.has_value());  // the stationary law is unique
    if (!law) continue;
    const std::size_t n = law->states.size();

    // mu must be a probability law. A rescaled mu still satisfies every
    // balance equation but rescales g, so the total mass is checked on its own.
    BigInt mass = 0;
    int negativeWeights = 0;
    for (const BigInt& w : law->weight) {
      mass = mass + w;
      if (w.sign() < 0) ++negativeWeights;
    }
    CHECK(mass == law->total);
    CHECK_EQ(negativeWeights, 0);
    // mu Q = 0 in every balance equation, including the one the solve replaced.
    int unbalanced = 0;
    for (std::size_t y = 0; y < n; ++y) {
      BigInt inflow = 0;
      for (std::size_t x = 0; x < n; ++x)
        if (law->generator[x][y] != 0) inflow = inflow + law->weight[x] * law->generator[x][y];
      if (!inflow.isZero()) ++unbalanced;
    }
    CHECK_EQ(unbalanced, 0);

    BigInt exitRate = 0;  // total * sum_x mu(x) |F(x)|
    for (std::size_t x = 0; x < n; ++x)
      exitRate = exitRate + law->weight[x] * std::popcount(law->states[x].col[0]);
    CHECK(exitRate.sign() > 0);
    if (exitRate.sign() <= 0) continue;
    const BigInt num = S * law->total;  // S g = num / den
    const BigInt& den = exitRate;

    mcert::Certificate cert({c.W, c.A, c.B, c.C});
    long long bestUpper = std::numeric_limits<long long>::max();
    long long bestLower = std::numeric_limits<long long>::min();
    for (Rounding rounding : kRoundings) {
      std::vector<Value> h(cert.epochRows(), 0), U;
      for (int it = 1; it <= 60; ++it) {
        cert.sweep(h, U, rounding);
        const mcert::ResidualSummary s = mcert::summarize(U, h);
        if (rounding == Rounding::Up) {
          CHECK(BigInt(s.maxResidual) * den >= num);  // max_residual >= S g
          bestUpper = std::min(bestUpper, static_cast<long long>(s.maxResidual));
        } else {
          CHECK(BigInt(s.minResidual) * den <= num);  // min_residual <= S g
          bestLower = std::max(bestLower, static_cast<long long>(s.minResidual));
        }
        mcert::updatePotential(U, s.minU, h);
      }
    }
    CHECK(bestLower <= bestUpper);
    const long long tooLow = exact::floorRatio(99 * num, 100 * den);  // largest claim <= 0.99 S g
    CHECK(bestLower > tooLow);       // refuted
    CHECK(!(bestUpper <= tooLow));   // never certified
    const long long generous = exact::ceilRatio(101 * num, 100 * den);  // smallest claim >= 1.01 S g
    CHECK(bestUpper <= generous);    // positive control: certified
    if (failures != failuresBefore)
      std::cerr << "  case W=" << c.W << " A=" << c.A << " B=" << c.B << " C=" << c.C
                << " floor(S*g)=" << exact::floorRatio(num, den) << " best_lower=" << bestLower
                << " best_upper=" << bestUpper << '\n';
  }
}

void testOverflowIsReported() {
  mcert::Certificate cert({1, 1, 1, 1});
  const std::vector<Value> h(cert.epochRows(), std::numeric_limits<Value>::max());
  std::vector<Value> U;
  bool threw = false;
  try {
    cert.sweep(h, U, Rounding::Up);
  } catch (const std::overflow_error&) {
    threw = true;
  }
  CHECK(threw);
}

void testThreadCountDoesNotChangeValues() {
#ifdef _OPENMP
  mcert::Certificate cert({5, 3, 3, 2});
  std::vector<Value> h(cert.epochRows(), 0), U, one, four;
  cert.sweep(h, U, Rounding::Up);
  mcert::updatePotential(U, mcert::summarize(U, h).minU, h);  // non-zero h exercises the exit terms
  const int saved = omp_get_max_threads();
  omp_set_num_threads(1);
  cert.sweep(h, one, Rounding::Up);
  omp_set_num_threads(4);
  cert.sweep(h, four, Rounding::Up);
  omp_set_num_threads(saved);
  CHECK(one == four);
#endif
}

}  // namespace

int main() {
  testColumnPrimitives();
  testRejectsBadParameters();
  testEpochIndexRoundTrip();
  testWidthOneIsExactlyOne();
  testHandComputedFirstSweep();
  testSolverMatchesReference();
  testCertifiedIntervalContainsExactMean();
  testOverflowIsReported();
  testThreadCountDoesNotChangeValues();
  std::cout << checks << " checks, " << failures << " failures\n";
  return failures == 0 ? 0 : 1;
}
