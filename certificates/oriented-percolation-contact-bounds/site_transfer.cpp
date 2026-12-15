// Transfer through a cut separating the completed output prefix from the input
// suffix.
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <type_traits>
#include <vector>
using std::vector;
using U = uint32_t;
using I = int64_t;
struct Suffix {
  int next;
  bool enabled;
};
struct Prefix {
  U word;
  int previous;
  int next[2];
};
struct Level {
  vector<U> suffix_words;
  vector<Suffix> suffix;
  vector<Prefix> prefix;
};
struct Model {
  int L, p, d;
  vector<Level> level;
  vector<U> masks;
  vector<int> end, start, shift;
  explicit Model(int width, int num, int den)
      : L(width), p(num), d(den), level(L + 1) {
    // Extendible substrings of an availability sequence have no internal 010.
    level[L].suffix_words = {0};
    for (int k = L - 1; k >= 0; --k) {
      auto &s = level[k];
      const auto &child = level[k + 1].suffix_words;
      for (int j = 0; j < (int)child.size(); ++j)
        for (int a = 0; a < 2; ++a) {
          U w = 2 * child[j] + a;
          if (L - k >= 3 && (w & 7) == 2)
            continue;
          s.suffix_words.push_back(w);
          s.suffix.push_back({j, bool(a)});
        }
    }
    level[1].prefix.push_back({1, 1, {0, 0}});
    for (int k = 1; k < L; ++k) {
      auto &cur = level[k].prefix;
      auto &child = level[k + 1].prefix;
      vector<U> keys;
      keys.reserve(2 * cur.size());
      for (auto &x : cur)
        for (int b = 0; b < 2; ++b)
          keys.push_back(2 * (x.word | (U(x.previous | b) << k)) + b);
      std::sort(keys.begin(), keys.end());
      keys.erase(std::unique(keys.begin(), keys.end()), keys.end());
      for (auto key : keys)
        child.push_back({key / 2, int(key % 2), {0, 0}});
      for (auto &x : cur)
        for (int b = 0; b < 2; ++b) {
          U key = 2 * (x.word | (U(x.previous | b) << k)) + b;
          x.next[b] = int(std::lower_bound(keys.begin(), keys.end(), key) -
                          keys.begin());
        }
    }
    for (auto &x : level[L].prefix) {
      if (masks.empty() || masks.back() != x.word)
        masks.push_back(x.word);
      end.push_back(int(masks.size() - 1));
    }
    auto &s = level[0].suffix_words;
    for (auto w : masks) {
      auto it = std::lower_bound(s.begin(), s.end(), w);
      if (it == s.end() || *it != w)
        throw std::logic_error("availability mask outside the suffix language");
      start.push_back(int(it - s.begin()));
    }
    // The homogeneous tail can introduce a 010 across the truncation only
    // if the newly filled bit is zero, whereas it is one.
    for (auto w : s) {
      auto z = (w >> 1) | (1u << (L - 1));
      auto it = std::lower_bound(s.begin(), s.end(), z);
      if (it == s.end() || *it != z)
        throw std::logic_error("shift outside the suffix language");
      shift.push_back(int(it - s.begin()));
    }
  }
  template <class T> T mix(T lo, T hi, int mode) const {
    if constexpr (std::is_floating_point_v<T>)
      return lo + (double(p) / d) * (hi - lo);
    else {
      __int128 n = (__int128)(d - p) * lo + (__int128)p * hi;
      return T(n / d + ((mode > 0 && n % d > 0) ? 1 : 0) -
               ((mode < 0 && n % d < 0) ? 1 : 0));
    }
  }
  template <class T> void step(const T *h, T *out, T unit, int mode) const {
    vector<T> next(end.size());
    for (size_t i = 0; i < end.size(); ++i)
      next[i] = h[end[i]];
    for (int k = L - 1; k >= 1; --k) {
      auto &s = level[k];
      size_t n = s.suffix.size(), m = level[k + 1].suffix_words.size();
      vector<T> value(s.prefix.size() * n);
#pragma omp parallel for schedule(static) if (value.size() > 32768)
      for (size_t idx = 0; idx < s.prefix.size(); ++idx) {
        auto &pre = s.prefix[idx];
        const T *a = next.data() + pre.next[0] * m,
                *b = next.data() + pre.next[1] * m;
        for (size_t j = 0; j < n; ++j) {
          auto v = s.suffix[j];
          value[idx * n + j] =
              v.enabled ? mix(a[v.next], b[v.next], mode) : a[v.next];
        }
      }
      next.swap(value);
    }
    auto &s = level[0];
    const int last = int(s.suffix.size()) - 1;
    vector<T> entry_value(last + 1);
    if constexpr (std::is_floating_point_v<T>)
      entry_value[last] = next.back() - unit * 2 * (d - p) / p;
    else {
      I a = -unit * 2 * (d - p);
      entry_value[last] =
          next.back() + a / p - ((mode < 0 && a % p < 0) ? 1 : 0);
    }
    for (int i = last - 1; i >= 0; --i) {
      T fail = entry_value[shift[i]] - 2 * unit;
      entry_value[i] =
          s.suffix[i].enabled ? mix(fail, next[s.suffix[i].next], mode) : fail;
    }
    for (size_t i = 0; i < start.size(); ++i)
      out[i] = unit + entry_value[start[i]];
  }
};
extern "C" {
Model *model(int l, int p, int d) { return new Model(l, p, d); }
int count(Model *m) { return int(m->masks.size()); }
void words(Model *m, U *out) {
  std::copy(m->masks.begin(), m->masks.end(), out);
}
void step(Model *m, const double *h, double *out, double unit) {
  m->step(h, out, unit, 0);
}
void exact(Model *m, const I *h, I *out, I unit, int mode) {
  m->step(h, out, unit, mode);
}
}
