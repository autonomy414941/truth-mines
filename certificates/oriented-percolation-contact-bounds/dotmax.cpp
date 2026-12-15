// Maxima of exact signed integer matrix products, batched across columns of the
// result.
#include <algorithm>
#include <cstdint>
#include <limits>
extern "C" void maxima(const int64_t *A, const int64_t *B, int64_t *out,
                       int rows, int rank, int tails) {
#pragma omp parallel for schedule(static)
  for (int start = 0; start < rows; start += 4) {
    int64_t best[4];
    std::fill_n(best, 4, INT64_MIN);
    for (int t = 0; t < tails; t += 64) {
      int width = std::min(tails - t, 64);
      alignas(64) int64_t acc[4][64] = {};
      for (int k = 0; k < rank; ++k) {
        const int64_t *b = B + int64_t(k) * tails + t;
        for (int rr = 0; rr < std::min(4, rows - start); ++rr) {
          auto a = A[(start + rr) * rank + k];
#pragma omp simd
          for (int i = 0; i < width; ++i)
            acc[rr][i] += a * b[i];
        }
      }
      for (int rr = 0; rr < std::min(4, rows - start); ++rr)
        best[rr] =
            std::max(best[rr], *std::max_element(acc[rr], acc[rr] + width));
    }
    std::copy_n(best, std::min(4, rows - start), out + start);
  }
}
