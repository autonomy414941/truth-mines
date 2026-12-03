// Integer upper transfer for a full window, using a shared table for the
// homogeneous tail.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using I = int32_t;
using W = int64_t;
using Z = size_t;
static_assert(sizeof(Z) >= 8, "the full window needs 64-bit indices");
constexpr W denominator = 8192, numerator = 5247, D = denominator * denominator;
constexpr W Q[] = {0, numerator * denominator,
                   numerator * (2 * denominator - numerator)};
constexpr I scale = 1000000;
I upper(I lo, I hi, W weight) {
  return I(W(lo) + ((weight * (W(hi) - lo) + D - 1) >> 26));
}
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  if constexpr (std::endian::native != std::endian::little)
    return 2;
  int L = atoi(argv[1]), steps = atoi(argv[3]);
  if (L < 6 || L > 32 || steps < 1)
    return 2;
  Z N = Z(1) << (L - 1), cut = 4,
    begin = 4 * N - (4 * N >> cut);
  std::vector<I> H(N), V(2 * N), F(4 * N - begin);
  FILE *file = fopen(argv[2], "rb");
  if (!file || fread(H.data(), sizeof(I), N, file) != N || fgetc(file) != EOF)
    return 3;
  fclose(file);
  for (int pass = 0; pass < steps; ++pass) {
    auto mm = std::minmax_element(H.begin(), H.end());
    if (std::max(std::abs(W(*mm.first)), std::abs(W(*mm.second))) +
            scale * (2 * L + 10) >
        2000000000LL)
      return 4;
#pragma omp parallel for
    for (Z i = 0; i < N; ++i)
      V[2 * i] = V[2 * i + 1] = H[i];
    for (int j = 0; j < L - 1; ++j) {
      Z stride = Z(1) << j;
#pragma omp parallel for schedule(static)
      for (Z start = 0; start < N / 2; start += 32768) {
        Z end = std::min(N / 2, start + 32768);
        for (Z i = start; i < end;) {
          Z stop = std::min(end, (i | size_t(stride - 1)) + 1);
          Z ix = (i / stride) * 4 * stride + (i % stride);
          for (; i < stop; ++i, ++ix) {
            I z = V[ix], h = V[ix + 2 * stride], y = V[ix + stride],
              o = V[ix + 3 * stride];
            V[ix + 2 * stride] = upper(z, h, Q[1]);
            V[ix + stride] = upper(y, o, Q[1]);
            V[ix + 3 * stride] = upper(y, o, Q[2]);
          }
        }
      }
    }
    F.back() = V.back() + I(-W(2) * scale * (D - Q[2]) / Q[2]);
    for (Z span = 1; span < F.size(); span *= 2) {
#pragma omp parallel for if (span > 32768)
      for (Z i = 4 * N - 2 * span; i < 4 * N - span; ++i)
        F[i - begin] = upper(F[(i / 2 + 2 * N) - begin] - 2 * scale, V[i / 2],
                             Q[(i & 1) + ((i >> 1) & 1)]);
    }
    W mx = INT64_MIN, mn = INT64_MAX;
#pragma omp parallel for reduction(max : mx) reduction(min : mn)
    for (Z s = 0; s < N; ++s) {
      Z i = 4 * s + 2;
      std::array<Z, 4> marks;
      for (int j = 0; j < 4; ++j) {
        marks[j] = i;
        i = i / 2 + 2 * N;
      }
      I value = F[i - begin];
      for (int j = 3; j >= 0; --j) {
        i = marks[j];
        value = upper(value - 2 * scale, V[i / 2], Q[(i & 1) + ((i >> 1) & 1)]);
      }
      value += scale;
      W diff = W(value) - H[s];
      mx = std::max(mx, diff);
      mn = std::min(mn, diff);
      H[s] = value;
    }
    printf("pass %d drift upper min %lld max %lld / %d across %zu rows\n", pass,
           (long long)mn, (long long)mx, scale, N);
    fflush(stdout);
    if (mx < 0)
      return 0;
  }
  return 1;
}
