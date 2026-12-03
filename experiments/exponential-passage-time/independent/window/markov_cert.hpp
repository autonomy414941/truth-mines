// markov_cert.hpp
//
// Finite Markov certificate for the mean epoch duration of a capped
// three-column growth chain. README.md states the model and what each
// reported number certifies.
//
// A column is a bit mask over physical rows 0..W-1 (bit r = row r).
// F (front, column x), M (middle, x-1) and R (rear, x-2) are the columns.
// Certificate values are integers in units of 1/kScale time units.

#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <ostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace mcert {

using Mask = std::uint32_t;
using Value = std::uint32_t;

inline constexpr std::uint64_t kScale = 1000000;
inline constexpr int kMaxWidth = 17;
inline constexpr std::uint64_t kValueMax = std::numeric_limits<Value>::max();

// Largest numerator of one transient row: kScale, at most W exit terms and at
// most 10W infection edges (3 + 4 + 3 neighbours per row of F, M, R), each
// weighted by a stored value.
static_assert(kScale + 11ull * kMaxWidth * kValueMax < std::numeric_limits<std::uint64_t>::max(),
              "row numerator must fit in 64 bits");

enum class Rounding { Up, Down };

struct Params {
  int width = 1;  // W, odd
  int capF = 1;   // A: max runs in F
  int capM = 1;   // B: max runs in M
  int capR = 1;   // C: max runs in R
};

inline void validate(const Params& p) {
  if (p.width < 1 || p.width > kMaxWidth || p.width % 2 == 0)
    throw std::invalid_argument("W must be odd and between 1 and " + std::to_string(kMaxWidth));
  if (p.capF < 1 || p.capM < 1 || p.capR < 1) throw std::invalid_argument("run caps A, B, C must be positive");
}

// ---------------------------------------------------------------------------
// Column primitives

inline int centerRow(int width) { return width / 2; }
inline Mask allRows(int width) { return (Mask{1} << width) - 1; }
inline Mask rowBit(int row) { return Mask{1} << row; }
inline bool hasRow(Mask m, int row) { return ((m >> row) & 1u) != 0; }

// Number of maximal runs of consecutive occupied rows (counts run starts).
inline int runCount(Mask m) { return std::popcount(static_cast<Mask>(m & ~(m << 1))); }

// Rows row-1 and row+1 that exist inside the window.
inline Mask verticalNeighbours(int row, int width) {
  Mask nb = 0;
  if (row > 0) nb |= rowBit(row - 1);
  if (row + 1 < width) nb |= rowBit(row + 1);
  return nb;
}

// Re-centres a column at an exit in physical row exitRow: old row r becomes
// row r - exitRow + centre, and rows leaving [0, width) are dropped.
inline Mask recenter(Mask m, int exitRow, int width) {
  const int shift = centerRow(width) - exitRow;
  const Mask moved = shift >= 0 ? (m << shift) : (m >> -shift);
  return moved & allRows(width);
}

// Keeps at most `cap` runs: the run holding the centre row first (if any),
// then the other runs by decreasing length, equal lengths by lowest start row.
inline Mask trimToCap(Mask m, int cap, int width) {
  struct Run {
    int start;
    int length;
  };
  std::array<Run, kMaxWidth> runs{};
  int count = 0;
  for (int row = 0; row < width;) {
    if (!hasRow(m, row)) {
      ++row;
      continue;
    }
    const int start = row;
    while (row < width && hasRow(m, row)) ++row;
    runs[static_cast<std::size_t>(count++)] = Run{start, row - start};
  }
  if (count <= cap) return m;

  const int center = centerRow(width);
  auto holdsCenter = [center](const Run& r) { return r.start <= center && center < r.start + r.length; };
  std::sort(runs.begin(), runs.begin() + count, [&](const Run& a, const Run& b) {
    if (holdsCenter(a) != holdsCenter(b)) return holdsCenter(a);
    if (a.length != b.length) return a.length > b.length;
    return a.start < b.start;
  });
  Mask kept = 0;
  for (int i = 0; i < cap; ++i) {
    const Run& r = runs[static_cast<std::size_t>(i)];
    kept |= ((Mask{1} << r.length) - 1) << r.start;
  }
  return kept;
}

// ---------------------------------------------------------------------------
// Allowed masks of one column

// An empty row whose infection keeps the column within its run cap.
struct Candidate {
  std::int32_t rankAfter;  // rank of mask|row among members with one more row
  std::uint8_t row;
  std::uint8_t vertical;  // occupied rows row-1, row+1 of the same column
};

struct ColumnSet {
  std::vector<std::vector<Mask>> byCount;    // byCount[k]: members with k rows, ascending
  std::vector<std::int32_t> rankInCount;     // by mask: index inside byCount[popcount], or -1
  std::vector<std::int32_t> rank;            // by mask: index inside members, or -1
  std::vector<Mask> members;                 // ascending
  std::vector<std::uint32_t> candidateBegin;  // by mask (2^W + 1 entries): range in candidates
  std::vector<Candidate> candidates;

  std::uint64_t size() const { return members.size(); }
  std::uint64_t count(int rows) const { return byCount[static_cast<std::size_t>(rows)].size(); }
};

inline ColumnSet buildColumnSet(int width, int cap, bool needsCenter) {
  const Mask limit = Mask{1} << width;
  const int center = centerRow(width);
  ColumnSet set;
  set.byCount.assign(static_cast<std::size_t>(width) + 1, std::vector<Mask>{});
  set.rankInCount.assign(limit, -1);
  set.rank.assign(limit, -1);
  for (Mask m = 0; m < limit; ++m) {
    if (runCount(m) > cap || (needsCenter && !hasRow(m, center))) continue;
    std::vector<Mask>& group = set.byCount[static_cast<std::size_t>(std::popcount(m))];
    set.rankInCount[m] = static_cast<std::int32_t>(group.size());
    group.push_back(m);
    set.rank[m] = static_cast<std::int32_t>(set.members.size());
    set.members.push_back(m);
  }
  set.candidateBegin.assign(static_cast<std::size_t>(limit) + 1, 0);
  for (Mask m = 0; m < limit; ++m) {
    set.candidateBegin[m] = static_cast<std::uint32_t>(set.candidates.size());
    if (set.rank[m] < 0) continue;
    for (int row = 0; row < width; ++row) {
      if (hasRow(m, row)) continue;
      const Mask after = m | rowBit(row);
      if (set.rank[after] < 0) continue;  // the cap forbids this infection: event suppressed
      set.candidates.push_back(Candidate{set.rankInCount[after], static_cast<std::uint8_t>(row),
                                         static_cast<std::uint8_t>(std::popcount(m & verticalNeighbours(row, width)))});
    }
  }
  set.candidateBegin[limit] = static_cast<std::uint32_t>(set.candidates.size());
  return set;
}

// ---------------------------------------------------------------------------
// Certificate sweep

struct ResidualSummary {
  std::int64_t minResidual = 0;  // min over epoch states of U - h
  std::int64_t maxResidual = 0;  // max over epoch states of U - h
  std::uint64_t argMin = 0;      // first epoch index attaining minResidual
  std::uint64_t argMax = 0;      // first epoch index attaining maxResidual
  Value minU = 0;
  Value maxU = 0;
};

inline ResidualSummary summarize(const std::vector<Value>& U, const std::vector<Value>& h) {
  if (U.empty() || U.size() != h.size()) throw std::invalid_argument("U and h must be non-empty and equally long");
  ResidualSummary s;
  s.minResidual = s.maxResidual = static_cast<std::int64_t>(U[0]) - static_cast<std::int64_t>(h[0]);
  s.minU = s.maxU = U[0];
  for (std::uint64_t e = 1; e < U.size(); ++e) {
    const std::int64_t r = static_cast<std::int64_t>(U[e]) - static_cast<std::int64_t>(h[e]);
    if (r < s.minResidual) {
      s.minResidual = r;
      s.argMin = e;
    }
    if (r > s.maxResidual) {
      s.maxResidual = r;
      s.argMax = e;
    }
    s.minU = std::min(s.minU, U[e]);
    s.maxU = std::max(s.maxU, U[e]);
  }
  return s;
}

// Next potential: h = U - min U.
inline void updatePotential(const std::vector<Value>& U, Value minU, std::vector<Value>& h) {
  h.resize(U.size());
  for (std::uint64_t e = 0; e < U.size(); ++e) h[e] = U[e] - minU;
}

class Certificate {
 public:
  explicit Certificate(const Params& params);

  const Params& params() const { return params_; }
  const ColumnSet& frontSet() const { return front_; }
  const ColumnSet& middleSet() const { return middle_; }
  const ColumnSet& rearSet() const { return rear_; }

  std::uint64_t transientRows() const { return transientRows_; }
  std::uint64_t epochRows() const { return epochRows_; }
  std::uint64_t largestLayerRows() const { return largestLayerRows_; }
  int layerCount() const;
  // Bytes of the large allocations: two layer buffers, the h and U tables and
  // the lookup tables.
  std::uint64_t plannedBytes() const;

  // Epoch states are (M, R) with F = {centre}, indexed rank(M) * |R set| + rank(R).
  std::uint64_t epochIndex(Mask middle, Mask rear) const;
  Mask epochMiddle(std::uint64_t e) const { return middle_.members[e / rear_.size()]; }
  Mask epochRear(std::uint64_t e) const { return rear_.members[e % rear_.size()]; }

  void setProgress(std::ostream* out) { progress_ = out; }

  // Evaluates every transient row, from the layer with the most occupied cells
  // down, and stores into U the rounded value of each row with F = {centre}.
  // Returns the number of rows evaluated. Throws std::overflow_error if a value
  // does not fit in Value.
  std::uint64_t sweep(const std::vector<Value>& h, std::vector<Value>& U, Rounding rounding);

 private:
  // All rows whose columns hold f, m, r occupied rows, laid out as
  // [rank of F][rank of M][rank of R] with ranks inside each popcount group.
  struct Block {
    int f;
    int m;
    int r;
    std::uint64_t offset;     // first row of the block inside its layer
    std::uint64_t firstItem;  // work item of the block's first F mask
  };
  // All rows with f + m + r = n occupied cells. One work item = one F mask of
  // one block, i.e. a (count of M masks) x (count of R masks) slab.
  struct Layer {
    std::vector<Block> blocks;
    std::uint64_t rows = 0;
    std::uint64_t items = 0;
  };

  static constexpr std::uint64_t kNoBlock = std::numeric_limits<std::uint64_t>::max();

  std::uint64_t blockOffset(int f, int m, int r) const {
    const std::size_t side = static_cast<std::size_t>(params_.width) + 2;
    return offsets_[(static_cast<std::size_t>(f) * side + static_cast<std::size_t>(m)) * side +
                    static_cast<std::size_t>(r)];
  }
  std::uint64_t sweepLayer(const Layer& layer, const Value* next, Value* cur, const Value* h, Value* U,
                           Rounding rounding, int& overflow) const;
  std::uint64_t sweepItem(const Block& block, std::uint64_t frontRank, const Value* next, Value* cur,
                          const Value* h, Value* U, Rounding rounding, int& overflow) const;

  Params params_;
  ColumnSet front_;
  ColumnSet middle_;
  ColumnSet rear_;
  std::vector<std::int32_t> exitMiddle_;  // [y * 2^W + F]: middle_.rank of trim_B(recenter(F, y))
  std::vector<std::int32_t> exitRear_;    // [y * 2^W + M]: rear_.rank of trim_C(recenter(M, y))
  std::vector<Layer> layers_;             // index: total occupied cells
  std::vector<std::uint64_t> offsets_;    // (f, m, r) -> Block::offset, or kNoBlock
  std::uint64_t transientRows_ = 0;
  std::uint64_t epochRows_ = 0;
  std::uint64_t largestLayerRows_ = 0;
  std::vector<Value> bufferA_;
  std::vector<Value> bufferB_;
  std::ostream* progress_ = nullptr;
};

inline Certificate::Certificate(const Params& params) : params_(params) {
  validate(params_);
  const int W = params_.width;
  front_ = buildColumnSet(W, params_.capF, true);
  middle_ = buildColumnSet(W, params_.capM, true);
  rear_ = buildColumnSet(W, params_.capR, false);

  // Exit tables. The new front is {centre}; the new middle comes from the old
  // front and the new rear from the old middle; the old rear is discarded.
  const std::size_t masks = std::size_t{1} << W;
  exitMiddle_.assign(static_cast<std::size_t>(W) * masks, -1);
  exitRear_.assign(static_cast<std::size_t>(W) * masks, -1);
  for (int y = 0; y < W; ++y) {
    for (Mask f : front_.members) {
      if (!hasRow(f, y)) continue;
      const Mask m = trimToCap(recenter(f, y, W), params_.capM, W);
      if (middle_.rank[m] < 0) throw std::logic_error("exit produced a middle column outside the epoch states");
      exitMiddle_[static_cast<std::size_t>(y) * masks + f] = middle_.rank[m];
    }
    for (Mask m : middle_.members) {
      const Mask r = trimToCap(recenter(m, y, W), params_.capR, W);
      if (rear_.rank[r] < 0) throw std::logic_error("exit produced a rear column outside the epoch states");
      exitRear_[static_cast<std::size_t>(y) * masks + m] = rear_.rank[r];
    }
  }

  // Layers by total occupied cells. Every infection adds one cell, so layer n
  // only reads layer n + 1.
  const std::size_t side = static_cast<std::size_t>(W) + 2;
  offsets_.assign(side * side * side, kNoBlock);
  layers_.assign(3 * static_cast<std::size_t>(W) + 1, Layer{});
  for (int f = 1; f <= W; ++f) {
    for (int m = 1; m <= W; ++m) {
      for (int r = 0; r <= W; ++r) {
        const std::uint64_t nf = front_.count(f), nm = middle_.count(m), nr = rear_.count(r);
        if (nf == 0 || nm == 0 || nr == 0) continue;
        Layer& layer = layers_[static_cast<std::size_t>(f + m + r)];
        layer.blocks.push_back(Block{f, m, r, layer.rows, layer.items});
        offsets_[(static_cast<std::size_t>(f) * side + static_cast<std::size_t>(m)) * side +
                 static_cast<std::size_t>(r)] = layer.rows;
        layer.rows += nf * nm * nr;
        layer.items += nf;
      }
    }
  }
  for (const Layer& layer : layers_) {
    transientRows_ += layer.rows;
    largestLayerRows_ = std::max(largestLayerRows_, layer.rows);
  }
  if (transientRows_ != front_.size() * middle_.size() * rear_.size())
    throw std::logic_error("layer layout does not cover every transient row");
  epochRows_ = middle_.size() * rear_.size();
}

inline int Certificate::layerCount() const {
  return static_cast<int>(std::count_if(layers_.begin(), layers_.end(), [](const Layer& l) { return l.rows > 0; }));
}

inline std::uint64_t Certificate::plannedBytes() const {
  auto setBytes = [](const ColumnSet& s) -> std::uint64_t {
    return (s.rankInCount.size() + s.rank.size() + s.candidateBegin.size()) * 4 + s.members.size() * 2 * sizeof(Mask) +
           s.candidates.size() * sizeof(Candidate);
  };
  const std::uint64_t layerBuffers = 2 * largestLayerRows_ * sizeof(Value);
  const std::uint64_t epochTables = 2 * epochRows_ * sizeof(Value);
  const std::uint64_t tables = (exitMiddle_.size() + exitRear_.size()) * sizeof(std::int32_t) + setBytes(front_) +
                               setBytes(middle_) + setBytes(rear_) + offsets_.size() * sizeof(std::uint64_t);
  return layerBuffers + epochTables + tables;
}

inline std::uint64_t Certificate::epochIndex(Mask middle, Mask rear) const {
  const Mask limit = Mask{1} << params_.width;
  if (middle >= limit || rear >= limit || middle_.rank[middle] < 0 || rear_.rank[rear] < 0)
    throw std::out_of_range("not an epoch state");
  return static_cast<std::uint64_t>(middle_.rank[middle]) * rear_.size() + static_cast<std::uint64_t>(rear_.rank[rear]);
}

inline std::uint64_t Certificate::sweep(const std::vector<Value>& h, std::vector<Value>& U, Rounding rounding) {
  if (h.size() != epochRows_) throw std::invalid_argument("h must have one entry per epoch state");
  if (&h == &U) throw std::invalid_argument("h and U must be different vectors");
  U.assign(epochRows_, 0);
  if (bufferA_.size() != largestLayerRows_) {
    bufferA_.assign(largestLayerRows_, 0);
    bufferB_.assign(largestLayerRows_, 0);
  }
  Value* next = bufferA_.data();  // layer n + 1
  Value* cur = bufferB_.data();   // layer n
  std::uint64_t rows = 0;
  int overflow = 0;
  const auto start = std::chrono::steady_clock::now();
  for (int n = static_cast<int>(layers_.size()) - 1; n >= 0; --n) {
    const Layer& layer = layers_[static_cast<std::size_t>(n)];
    rows += sweepLayer(layer, next, cur, h.data(), U.data(), rounding, overflow);
    if (overflow != 0) throw std::overflow_error("a certificate value exceeds 32-bit storage");
    std::swap(next, cur);
    if (progress_ != nullptr && layer.rows > 0) {
      const std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - start;
      *progress_ << "layer=" << n << " layer_rows=" << layer.rows << " done_rows=" << rows << "/" << transientRows_
                 << " elapsed_s=" << elapsed.count() << std::endl;
    }
  }
  return rows;
}

inline std::uint64_t Certificate::sweepLayer(const Layer& layer, const Value* next, Value* cur, const Value* h,
                                             Value* U, Rounding rounding, int& overflow) const {
  const std::int64_t items = static_cast<std::int64_t>(layer.items);
  std::uint64_t rows = 0;
  int overflowSeen = 0;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : rows) reduction(| : overflowSeen)
  for (std::int64_t item = 0; item < items; ++item) {
    const std::uint64_t t = static_cast<std::uint64_t>(item);
    const auto after = std::upper_bound(layer.blocks.begin(), layer.blocks.end(), t,
                                        [](std::uint64_t value, const Block& b) { return value < b.firstItem; });
    const Block& block = *(after - 1);
    rows += sweepItem(block, t - block.firstItem, next, cur, h, U, rounding, overflowSeen);
  }
  overflow |= overflowSeen;
  return rows;
}

// One F mask of one block: every (M, R) with the block's row counts.
//
// Row value = round((kScale + sum over infection edges of V(successor)
//                    + sum over exit rows y of h(next epoch state)) / edges),
// where a healthy cell with k occupied nearest neighbours contributes k edges
// and every occupied F row contributes one exit edge.
inline std::uint64_t Certificate::sweepItem(const Block& block, std::uint64_t frontRank, const Value* next,
                                            Value* cur, const Value* h, Value* U, Rounding rounding,
                                            int& overflow) const {
  const int W = params_.width;
  const std::size_t masks = std::size_t{1} << W;
  const Mask F = front_.byCount[static_cast<std::size_t>(block.f)][frontRank];
  const std::vector<Mask>& middles = middle_.byCount[static_cast<std::size_t>(block.m)];
  const std::vector<Mask>& rears = rear_.byCount[static_cast<std::size_t>(block.r)];
  const std::uint64_t nM = middles.size();
  const std::uint64_t nR = rears.size();
  const std::uint64_t nMUp = block.m < W ? middle_.count(block.m + 1) : 0;
  const std::uint64_t nRUp = block.r < W ? rear_.count(block.r + 1) : 0;
  // Successor blocks; an offset is only used when an edge into that block exists.
  const std::uint64_t offF = blockOffset(block.f + 1, block.m, block.r);
  const std::uint64_t offM = blockOffset(block.f, block.m + 1, block.r);
  const std::uint64_t offR = blockOffset(block.f, block.m, block.r + 1);
  const std::uint64_t exitEdges = static_cast<std::uint64_t>(std::popcount(F));
  const std::uint64_t rearSetSize = rear_.size();
  const bool isEpochBlock = block.f == 1;  // F = {centre}

  const Candidate* const frontBegin = front_.candidates.data() + front_.candidateBegin[F];
  const Candidate* const frontEnd = front_.candidates.data() + front_.candidateBegin[F + 1];

  struct FrontEdge {
    std::uint64_t rate;
    std::uint64_t base;  // successor row = base + rank of R
  };
  struct MiddleEdge {
    std::uint64_t rateWithoutRear;
    std::uint64_t base;
    int row;
  };
  std::array<FrontEdge, kMaxWidth> frontEdges{};
  std::array<MiddleEdge, kMaxWidth> middleEdges{};

  for (std::uint64_t iM = 0; iM < nM; ++iM) {
    const Mask M = middles[iM];

    // The next epoch state depends on F, M and the exit row only.
    std::uint64_t exitSum = 0;
    for (Mask rest = F; rest != 0; rest &= rest - 1) {
      const std::size_t y = static_cast<std::size_t>(std::countr_zero(rest));
      const std::uint64_t newMiddle = static_cast<std::uint64_t>(exitMiddle_[y * masks + F]);
      const std::uint64_t newRear = static_cast<std::uint64_t>(exitRear_[y * masks + M]);
      exitSum += h[newMiddle * rearSetSize + newRear];
    }

    // F infections: neighbours F[z-1], F[z+1], M[z].
    int frontCount = 0;
    for (const Candidate* c = frontBegin; c != frontEnd; ++c) {
      const std::uint64_t rate = c->vertical + (hasRow(M, c->row) ? 1u : 0u);
      if (rate == 0) continue;
      frontEdges[static_cast<std::size_t>(frontCount++)] =
          FrontEdge{rate, offF + (static_cast<std::uint64_t>(c->rankAfter) * nM + iM) * nR};
    }
    // M infections: neighbours M[z-1], M[z+1], F[z], R[z]; R[z] is added per row.
    int middleCount = 0;
    const Candidate* const middleEnd = middle_.candidates.data() + middle_.candidateBegin[M + 1];
    for (const Candidate* c = middle_.candidates.data() + middle_.candidateBegin[M]; c != middleEnd; ++c) {
      middleEdges[static_cast<std::size_t>(middleCount++)] =
          MiddleEdge{c->vertical + (hasRow(F, c->row) ? 1u : 0u),
                     offM + (frontRank * nMUp + static_cast<std::uint64_t>(c->rankAfter)) * nR, c->row};
    }
    const std::uint64_t rearBase = offR + (frontRank * nM + iM) * nRUp;
    const std::uint64_t curBase = block.offset + (frontRank * nM + iM) * nR;
    const std::uint64_t epochBase =
        isEpochBlock ? static_cast<std::uint64_t>(middle_.rank[M]) * rearSetSize : std::uint64_t{0};

    for (std::uint64_t iR = 0; iR < nR; ++iR) {
      const Mask R = rears[iR];
      std::uint64_t numerator = kScale + exitSum;
      std::uint64_t edges = exitEdges;
      for (int k = 0; k < frontCount; ++k) {
        const FrontEdge& e = frontEdges[static_cast<std::size_t>(k)];
        numerator += e.rate * next[e.base + iR];
        edges += e.rate;
      }
      for (int k = 0; k < middleCount; ++k) {
        const MiddleEdge& e = middleEdges[static_cast<std::size_t>(k)];
        const std::uint64_t rate = e.rateWithoutRear + (hasRow(R, e.row) ? 1u : 0u);
        if (rate == 0) continue;
        numerator += rate * next[e.base + iR];
        edges += rate;
      }
      // R infections: neighbours R[z-1], R[z+1], M[z].
      const Candidate* const rearEnd = rear_.candidates.data() + rear_.candidateBegin[R + 1];
      for (const Candidate* c = rear_.candidates.data() + rear_.candidateBegin[R]; c != rearEnd; ++c) {
        const std::uint64_t rate = c->vertical + (hasRow(M, c->row) ? 1u : 0u);
        if (rate == 0) continue;
        numerator += rate * next[rearBase + static_cast<std::uint64_t>(c->rankAfter)];
        edges += rate;
      }
      std::uint64_t value = rounding == Rounding::Up ? (numerator + edges - 1) / edges : numerator / edges;
      if (value > kValueMax) {
        overflow = 1;
        value = kValueMax;
      }
      cur[curBase + iR] = static_cast<Value>(value);
      if (isEpochBlock) U[epochBase + static_cast<std::uint64_t>(rear_.rank[R])] = static_cast<Value>(value);
    }
  }
  return nM * nR;
}

// ---------------------------------------------------------------------------
// Formatting

// v / kScale with all six decimals; exact because kScale = 10^6.
inline std::string formatScaled(std::int64_t v) {
  const bool negative = v < 0;
  const std::uint64_t a = negative ? 0 - static_cast<std::uint64_t>(v) : static_cast<std::uint64_t>(v);
  std::string fraction = std::to_string(a % kScale);
  fraction.insert(0, 6 - fraction.size(), '0');
  return (negative ? "-" : "") + std::to_string(a / kScale) + "." + fraction;
}

// Row 0 first.
inline std::string formatRows(Mask m, int width) {
  std::string s(static_cast<std::size_t>(width), '0');
  for (int r = 0; r < width; ++r)
    if (hasRow(m, r)) s[static_cast<std::size_t>(r)] = '1';
  return s;
}

}  // namespace mcert
