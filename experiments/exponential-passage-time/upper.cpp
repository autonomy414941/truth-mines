// Integer Bellman transfer between consecutive advances of a moving window.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
using Value = std::int64_t;
constexpr Value scale = 1000000;

struct Shapes {
  int width, cap;
  std::vector<Mask> masks, additions;
  std::vector<int> index;
  std::vector<std::vector<int>> enlarged;
  Shapes(int w, int run_limit, bool rooted)
      : width(w), cap(run_limit), index(1 << w, -1) {
    Mask center = 1u << (w / 2), end = 1u << w;
    for (Mask m = 0; m < end; ++m) {
      if ((!rooted || (m & center)) && std::popcount(m & ~(m << 1)) <= cap) {
        index[m] = static_cast<int>(masks.size());
        masks.push_back(m);
      }
    }
    for (Mask m : masks) {
      Mask valid = 0;
      std::vector<int> next(w, -1);
      for (int j = 0; j < w; ++j) {
        Mask bit = 1u << j;
        if (!(m & bit) && index[m | bit] >= 0) {
          valid |= bit;
          next[j] = index[m | bit];
        }
      }
      additions.push_back(valid);
      enlarged.push_back(next);
    }
  }
  int shifted(Mask old, int y) const {
    int shift = width / 2 - y;
    Mask left =
        (shift >= 0 ? old << shift : old >> (-shift)) & ((1u << width) - 1);
    Mask kept = 0, center = 1u << (width / 2);
    for (int i = 0; left && i < cap; ++i) {
      Mask best = 0;
      for (Mask rest = left; rest;) {
        Mask low = rest & -rest, run = rest & (rest ^ (rest + low));
        if ((run & center) || std::popcount(run) > std::popcount(best))
          best = run;
        if (run & center)
          break;
        rest ^= run;
      }
      kept |= best;
      left ^= best;
    }
    int successor = index.at(kept);
    if (successor < 0)
      throw std::logic_error("trim produced an inadmissible mask");
    return successor;
  }
};

struct Transfer {
  int w;
  Shapes front, middle, rear;
  std::size_t nf, nm, nr;
  std::vector<std::vector<int>> middle_at_exit, rear_at_exit;
  Transfer(int width, int a, int b, int c)
      : w(width), front(w, a, true), middle(w, b, true), rear(w, c, false),
        nf(front.masks.size()), nm(middle.masks.size()), nr(rear.masks.size()) {
    for (Mask f : front.masks) {
      std::vector<int> next(w, -1);
      for (int y = 0; y < w; ++y)
        if (f & (1u << y))
          next[y] = middle.shifted(f, y);
      middle_at_exit.push_back(next);
    }
    for (Mask m : middle.masks) {
      std::vector<int> next(w);
      for (int y = 0; y < w; ++y)
        next[y] = rear.shifted(m, y);
      rear_at_exit.push_back(next);
    }
  }
  void run(int rounds) const {
    if (nf * nm * nr > std::numeric_limits<std::size_t>::max() / sizeof(int))
      throw std::overflow_error("allocation");
    const int seed = front.index.at(1u << (w / 2));
    std::vector<int> h(nr * nm), next(nr * nm), inside(nr * nm * nf);
    std::cout << "transient rows " << inside.size() << " epoch rows "
              << h.size() << "\n";
    for (int step = 1; step <= rounds; ++step) {
      // A direct exit east from the center has waiting time Exp(1).
      // Directed rounding adds at most one unit per internal infection.
      // Hence U <= max(h) + scale + 3*w + 1 by backward induction
      // (bound the remaining expected time by one).
      if (Value(*std::max_element(h.begin(), h.end())) + scale + 3 * w + 1 >=
          std::numeric_limits<int>::max())
        throw std::overflow_error("potential exceeds storage");
      for (int rear_count = w; rear_count >= 0; --rear_count) {
#pragma omp parallel for schedule(dynamic, 1)
        for (std::size_t ri = 0; ri < nr; ++ri) {
          Mask r = rear.masks[ri];
          if (std::popcount(r) != rear_count)
            continue;
          for (std::size_t mi = nm; mi-- > 0;) {
            Mask m = middle.masks[mi];
            std::size_t base = (ri * nm + mi) * nf;
            auto *row = inside.data() + base;
            for (std::size_t fi = nf; fi-- > 0;) {
              Mask f = front.masks[fi];
              int rate = std::popcount(f);
              Value total = scale;
              for (Mask bits = f; bits; bits &= bits - 1) {
                int y = std::countr_zero(bits);
                total += h[std::size_t(rear_at_exit[mi][y]) * nm +
                           middle_at_exit[fi][y]];
              }
              auto collect = [&](Mask bits, auto value) {
                rate += std::popcount(bits);
                while (bits) {
                  int y = std::countr_zero(bits);
                  total += value(y);
                  bits &= bits - 1;
                }
              };
              auto add_column = [&](const Shapes &shapes, std::size_t i,
                                    Mask word, Mask neighbor, Mask other,
                                    auto value) {
                Mask add = shapes.additions[i];
                collect(add & (word << 1), value);
                collect(add & (word >> 1), value);
                collect(add & neighbor, value);
                collect(add & other, value);
              };
              add_column(front, fi, f, m, 0,
                         [&](int y) { return row[front.enlarged[fi][y]]; });
              add_column(middle, mi, m, r, f, [&](int y) {
                return inside[(ri * nm + middle.enlarged[mi][y]) * nf + fi];
              });
              add_column(rear, ri, r, m, 0, [&](int y) {
                return inside[(std::size_t(rear.enlarged[ri][y]) * nm + mi) *
                                  nf +
                              fi];
              });
              row[fi] = static_cast<int>((total + rate - 1) / rate);
            }
            next[ri * nm + mi] = row[seed];
          }
        }
      }
      int high = std::numeric_limits<int>::min(),
          low = std::numeric_limits<int>::max();
      int baseline = *std::min_element(next.begin(), next.end());
      for (std::size_t i = 0; i < h.size(); ++i) {
        high = std::max(high, next[i] - h[i]);
        low = std::min(low, next[i] - h[i]);
        next[i] -= baseline;
      }
      std::cout << "pass " << step << " min " << low << " max " << high << " / "
                << scale << "\n"
                << std::flush;
      h.swap(next);
    }
  }
};

int main(int argc, char **argv) {
  if (argc != 6) {
    std::cerr << "width front_cap middle_cap rear_cap rounds\n";
    return 2;
  }
  int w = std::stoi(argv[1]), a = std::stoi(argv[2]), b = std::stoi(argv[3]),
      c = std::stoi(argv[4]), k = std::stoi(argv[5]);
  if (w < 1 || w > 17 || w % 2 == 0 || a < 1 || b < 1 || c < 1 || k < 1 ||
      k > 500)
    return 2;
  Transfer(w, a, b, c).run(k);
}
