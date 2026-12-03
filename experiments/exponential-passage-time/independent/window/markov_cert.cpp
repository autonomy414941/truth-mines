// markov_cert.cpp: command-line driver for markov_cert.hpp.

#include "markov_cert.hpp"

#include <charconv>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

constexpr const char* kUsage =
    "usage: markov_cert W A B C ITERATIONS [--round up|down] [--threads N]\n"
    "                   [--mem-limit-gib G] [--progress]\n"
    "  W            odd window width; rows 0..W-1, centre row W/2\n"
    "  A, B, C      positive run caps of the columns x, x-1, x-2\n"
    "  ITERATIONS   number of certificate sweeps, starting from h = 0\n"
    "  --round up   ceiling (default); max_residual / S bounds the mean epoch duration from above\n"
    "  --round down floor; min_residual / S bounds the mean epoch duration from below\n"
    "  --threads N  OpenMP threads (default: the OpenMP default)\n"
    "  --mem-limit-gib G  refuse to start if the planned memory exceeds G GiB (default 24)\n"
    "  --progress   print one line per layer to stderr\n";

struct Options {
  mcert::Params params;
  int iterations = 0;
  mcert::Rounding rounding = mcert::Rounding::Up;
  int threads = 0;  // 0: OpenMP default
  long long memLimitGiB = 24;
  bool progress = false;
  bool help = false;
};

long long parseInteger(std::string_view text, const char* what, long long low, long long high) {
  long long value = 0;
  const char* const end = text.data() + text.size();
  const auto [stop, error] = std::from_chars(text.data(), end, value);
  if (error != std::errc() || stop != end || value < low || value > high)
    throw std::invalid_argument(std::string(what) + " must be an integer in [" + std::to_string(low) + ", " +
                                std::to_string(high) + "], got '" + std::string(text) + "'");
  return value;
}

Options parseOptions(int argc, char** argv) {
  Options o;
  std::vector<std::string_view> positional;
  for (int i = 1; i < argc; ++i) {
    const std::string_view arg = argv[i];
    auto valueOf = [&](const char* flag) -> std::string_view {
      if (i + 1 >= argc) throw std::invalid_argument(std::string(flag) + " needs a value");
      return argv[++i];
    };
    if (arg == "-h" || arg == "--help") {
      o.help = true;
    } else if (arg == "--round") {
      const std::string_view v = valueOf("--round");
      if (v == "up")
        o.rounding = mcert::Rounding::Up;
      else if (v == "down")
        o.rounding = mcert::Rounding::Down;
      else
        throw std::invalid_argument("--round must be up or down");
    } else if (arg == "--threads") {
      o.threads = static_cast<int>(parseInteger(valueOf("--threads"), "--threads", 1, 1 << 16));
    } else if (arg == "--mem-limit-gib") {
      o.memLimitGiB = parseInteger(valueOf("--mem-limit-gib"), "--mem-limit-gib", 1, 1 << 20);
    } else if (arg == "--progress") {
      o.progress = true;
    } else if (arg.size() > 1 && arg[0] == '-') {
      throw std::invalid_argument("unknown option " + std::string(arg));
    } else {
      positional.push_back(arg);
    }
  }
  if (o.help) return o;
  if (positional.size() != 5) throw std::invalid_argument("expected W A B C ITERATIONS");
  constexpr long long kIntMax = std::numeric_limits<int>::max();
  o.params.width = static_cast<int>(parseInteger(positional[0], "W", 1, mcert::kMaxWidth));
  o.params.capF = static_cast<int>(parseInteger(positional[1], "A", 1, kIntMax));
  o.params.capM = static_cast<int>(parseInteger(positional[2], "B", 1, kIntMax));
  o.params.capR = static_cast<int>(parseInteger(positional[3], "C", 1, kIntMax));
  o.iterations = static_cast<int>(parseInteger(positional[4], "ITERATIONS", 1, kIntMax));
  mcert::validate(o.params);
  return o;
}

int threadCount(int requested) {
#ifdef _OPENMP
  if (requested > 0) omp_set_num_threads(requested);
  return omp_get_max_threads();
#else
  if (requested > 1) std::cerr << "note: built without OpenMP; running on one thread\n";
  return 1;
#endif
}

std::string epochState(const mcert::Certificate& cert, std::uint64_t e) {
  const int W = cert.params().width;
  return "M:" + mcert::formatRows(cert.epochMiddle(e), W) + ",R:" + mcert::formatRows(cert.epochRear(e), W);
}

int run(const Options& o) {
  const bool up = o.rounding == mcert::Rounding::Up;
  const int threads = threadCount(o.threads);
  mcert::Certificate cert(o.params);
  if (o.progress) cert.setProgress(&std::cerr);

  const mcert::Params& p = cert.params();
  std::cout << "params W=" << p.width << " A=" << p.capF << " B=" << p.capM << " C=" << p.capR
            << " S=" << mcert::kScale << " rounding=" << (up ? "up" : "down") << " iterations=" << o.iterations
            << " threads=" << threads << '\n';
  std::cout << "columns front_masks=" << cert.frontSet().size() << " middle_masks=" << cert.middleSet().size()
            << " rear_masks=" << cert.rearSet().size() << '\n';
  std::cout << "rows transient=" << cert.transientRows() << " epoch=" << cert.epochRows()
            << " layers=" << cert.layerCount() << " largest_layer=" << cert.largestLayerRows()
            << " planned_bytes=" << cert.plannedBytes() << '\n'
            << std::flush;

  const std::uint64_t limitBytes = static_cast<std::uint64_t>(o.memLimitGiB) << 30;
  if (cert.plannedBytes() > limitBytes) {
    std::cerr << "error: planned memory " << cert.plannedBytes() << " bytes exceeds --mem-limit-gib "
              << o.memLimitGiB << '\n';
    return 2;
  }

  std::vector<mcert::Value> h(cert.epochRows(), 0);
  std::vector<mcert::Value> U;
  std::int64_t best = 0;
  int bestIteration = 0;
  for (int it = 1; it <= o.iterations; ++it) {
    const auto start = std::chrono::steady_clock::now();
    const std::uint64_t swept = cert.sweep(h, U, o.rounding);
    const std::chrono::duration<double> seconds = std::chrono::steady_clock::now() - start;
    const mcert::ResidualSummary s = mcert::summarize(U, h);

    const std::int64_t certified = up ? s.maxResidual : s.minResidual;
    if (it == 1 || (up ? certified < best : certified > best)) {
      best = certified;
      bestIteration = it;
    }
    std::cout << "iter=" << it << " swept_rows=" << swept << " epoch_rows=" << U.size()
              << " min_residual=" << s.minResidual << " max_residual=" << s.maxResidual << " min_U=" << s.minU
              << " max_U=" << s.maxU << " argmin=" << epochState(cert, s.argMin)
              << " argmax=" << epochState(cert, s.argMax) << (up ? " upper_bound=" : " lower_bound=")
              << mcert::formatScaled(certified) << " seconds=" << std::fixed << std::setprecision(3)
              << seconds.count() << std::defaultfloat << '\n'
              << std::flush;
    mcert::updatePotential(U, s.minU, h);
  }
  std::cout << (up ? "best upper_bound=" : "best lower_bound=") << mcert::formatScaled(best)
            << " residual=" << best << " iter=" << bestIteration << '\n';
  return 0;
}

}  // namespace

int main(int argc, char** argv) {
  try {
    const Options o = parseOptions(argc, argv);
    if (o.help) {
      std::cout << kUsage;
      return 0;
    }
    return run(o);
  } catch (const std::invalid_argument& e) {
    std::cerr << "error: " << e.what() << '\n' << kUsage;
    return 1;
  } catch (const std::exception& e) {
    std::cerr << "error: " << e.what() << '\n';
    return 1;
  }
}
