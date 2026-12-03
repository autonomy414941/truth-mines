// Discounted exit mass of a finite Richardson colony, with an accelerated rear.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;
using Bits = std::uint64_t;
using Wide = __int128_t;

Integer ceiling(Wide a, Wide b) {
  return static_cast<Integer>((a + b - 1) / b);
}

Integer scaled_weight(int x, int numerator, int denominator, Integer scale) {
  Integer a = scale;
  if (x < 0)
    std::swap(numerator, denominator);
  for (int i = 0; i < std::abs(x); ++i) {
    Wide product = Wide(a) * numerator + denominator - 1;
    if (product / denominator > std::numeric_limits<Integer>::max())
      throw std::overflow_error("edge weight");
    a = static_cast<Integer>(product / denominator);
  }
  return a;
}

struct Box {
  int left, right, height, depth, kill_num, kill_den, tilt_num, tilt_den;
  Integer scale;
  std::vector<std::vector<Integer>> boundary;
  std::vector<Integer> full_prefix;
  Integer collect() {
    const int columns = left + right + 1, masks = 1 << height, full = masks - 1;
    boundary.assign(columns, std::vector<Integer>(masks));
    full_prefix.assign(columns + 1, 0);
    Wide budget = 0;
    for (int col = 0; col < columns; ++col) {
      int x = col - left;
      for (int y = 0; y < height; ++y) {
        Wide w = 0;
        auto add = [&](int dest) {
          w += scaled_weight(dest, tilt_num, tilt_den, scale);
        };
        if (col == 0)
          add(x - 1);
        if (col + 1 == columns)
          add(x + 1);
        if (y == 0)
          add(x);
        if (y + 1 == height)
          add(x);
        budget += w;
        if (budget > std::numeric_limits<Integer>::max() / 128)
          throw std::overflow_error("discounted mass accumulator");
        for (int mask = 0; mask < masks; ++mask)
          if (mask & (1 << y))
            boundary[col][mask] += static_cast<Integer>(w);
      }
      full_prefix[col + 1] = full_prefix[col] + boundary[col][full];
    }
    // Every rounded row is at most total boundary weight. At most
    // 4 * depth * height + height edges enter any recurrence.
    if (budget * (4 * depth * height + height) >
        std::numeric_limits<Integer>::max())
      throw std::overflow_error("successor sum");
    std::vector<Integer> next;
    Integer answer = 0;
    for (int col = columns - 1; col >= left; --col) {
      int d = std::min(depth, col + 1), offset = (d - 1) * height;
      Bits slab = (Bits(1) << (d * height)) - 1, stride = Bits(1) << offset;
      Bits top = 0, bottom = 0;
      for (int j = 0; j < d; ++j) {
        bottom |= Bits(1) << (j * height);
        top |= Bits(1) << (j * height + height - 1);
      }
      std::vector<Integer> current(slab + 1);
      for (int count = height; count >= 1; --count) {
#pragma omp parallel for schedule(dynamic, 1)
        for (int front = 1; front < masks; ++front) {
          if (std::popcount(static_cast<unsigned>(front)) != count)
            continue;
          Bits first = Bits(front) * stride;
          for (Bits s = first + stride; s-- > first;) {
            Bits vacant = slab ^ s;
            Bits toward_east =
                (s << height) | (col + 1 > d ? Bits(full) : Bits(0));
            Bits entrants[] = {vacant & toward_east, vacant & (s >> height),
                               vacant & ((s & ~top) << 1),
                               vacant & ((s & ~bottom) >> 1)};
            int rate = 0;
            Integer sum = 0;
            for (Bits e : entrants) {
              rate += std::popcount(e);
              while (e) {
                Bits bit = e & -e;
                sum += current[s | bit];
                e -= bit;
              }
            }
            if (col + 1 < columns) {
              int nd = std::min(depth, col + 2);
              Bits carry = d == depth ? s >> height : s;
              for (Bits b = front; b; b &= b - 1)
                sum += next[carry | ((b & -b) << ((nd - 1) * height))];
              rate += count;
            }
            Integer mass = full_prefix[col + 1 - d];
            Bits word = s;
            for (int j = 0; j < d; ++j, word >>= height)
              mass += boundary[col + 1 - d + j][word & full];
            Wide k = kill_num, b = kill_den;
            current[s] = ceiling(k * b * mass + b * (k + b) * sum,
                                 (k + b) * (k + b * rate));
          }
        }
      }
      if (col == left)
        answer = current[(Bits(1) << (height / 2)) << offset];
      std::cout << "column " << col - left << " rows " << (slab + 1 - stride)
                << "\n"
                << std::flush;
      next.swap(current);
    }
    return answer;
  }
};

int main(int argc, char **argv) {
  if (argc != 10) {
    std::cerr << "left right height depth theta_num theta_den tilt_num "
                 "tilt_den scale\n";
    return 2;
  }
  Box b{std::stoi(argv[1]),
        std::stoi(argv[2]),
        std::stoi(argv[3]),
        std::stoi(argv[4]),
        std::stoi(argv[5]),
        std::stoi(argv[6]),
        std::stoi(argv[7]),
        std::stoi(argv[8]),
        std::stoll(argv[9]),
        {},
        {}};
  if (b.left < 0 || b.right < 0 || Integer(b.left) + b.right > 60 ||
      b.height < 1 || b.height > 15 || b.height % 2 != 1 || b.depth < 1 ||
      b.depth > 10 || b.height * b.depth > 32 || b.left >= b.depth ||
      b.kill_num < 1 || b.kill_den < 1 || b.tilt_num <= b.tilt_den ||
      b.tilt_den < 1 || b.scale < 1)
    return 2;
  Integer result = b.collect();
  std::cout << "exit mass at seed <= " << result << " / " << b.scale << "\n";
  return result < b.scale ? 0 : 1;
}
