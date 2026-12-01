#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Count = std::uint64_t;
using Margin = __int128_t;

static void evaluate(std::vector<Count>& values, const std::vector<Count>& corners) {
    std::copy(corners.begin(), corners.end(), values.begin());
    for (std::size_t stride = 1, blocks = corners.size() / 2; blocks;
         stride *= 3, blocks /= 2) {
        for (std::size_t block = blocks; block-- > 0;) {
            const Count* source = values.data() + 2 * block * stride;
            Count* target = values.data() + 3 * block * stride;
            for (std::size_t i = 0; i < stride; ++i) {
                const Count at_zero = source[i];
                const Count at_infinity = source[stride + i];
                target[i] = at_zero;
                target[stride + i] = at_zero + at_infinity;
                target[2 * stride + i] = at_infinity;
            }
        }
    }
}

static void interpolate(std::vector<Margin>& values) {
    for (std::size_t stride = 1; stride < values.size(); stride *= 3) {
        for (std::size_t offset = 0; offset < values.size(); offset += 3 * stride) {
            Margin* block = values.data() + offset;
            for (std::size_t i = 0; i < stride; ++i) {
                block[stride + i] -= block[i] + block[2 * stride + i];
            }
        }
    }
}

using Index = std::uint32_t;
using Weights = std::array<unsigned, 3>;

constexpr std::array<Weights, 5> subdivision_weights{{
    {1, 0, 0}, {0, 0, 1}, {4, 2, 1}, {8, 8, 6}, {4, 6, 9}
}};

static Index insert_zero_digit(Index index, Index stride) {
    return index / stride * (3 * stride) + index % stride;
}

static Margin restrict_coefficient(const std::vector<Margin>& values, Index index,
                                   Index stride, const Weights& weights) {
    Margin result = 0;
    for (unsigned digit = 0; digit < weights.size(); ++digit) {
        Margin term;
        if (__builtin_mul_overflow(values[index + digit * stride], weights[digit], &term) ||
            __builtin_add_overflow(result, term, &result)) {
            throw std::overflow_error("Subdivision coefficient exceeds signed 128 bits");
        }
    }
    return result;
}

static bool certify(const std::vector<Margin>& values, const std::vector<Index>& negative) {
    if (negative.empty()) {
        return true;
    }
    if (values.size() == 1) {
        return false;
    }

    using Cases = std::array<std::vector<Index>, subdivision_weights.size()>;
    Cases selected_cases;
    std::size_t fewest_remaining = negative.size() * subdivision_weights.size() + 1;
    Index selected_stride = 0;
    for (Index stride = 1; stride < values.size(); stride *= 3) {
        std::vector<Index> lines;
        lines.reserve(negative.size());
        for (Index index : negative) {
            lines.push_back(index / (3 * stride) * stride + index % stride);
        }
        std::sort(lines.begin(), lines.end());
        lines.erase(std::unique(lines.begin(), lines.end()), lines.end());

        Cases cases;
        std::size_t remaining = 0;
        for (Index line : lines) {
            const Index index = insert_zero_digit(line, stride);
            for (std::size_t part = 0; part < cases.size(); ++part) {
                if (restrict_coefficient(values, index, stride, subdivision_weights[part]) < 0) {
                    cases[part].push_back(line);
                    ++remaining;
                }
            }
        }
        if (remaining == 0) {
            return true;
        }
        if (remaining < fewest_remaining) {
            fewest_remaining = remaining;
            selected_stride = stride;
            selected_cases = std::move(cases);
        }
    }

    std::vector<Margin> restricted(values.size() / 3);
    for (std::size_t part = 0; part < selected_cases.size(); ++part) {
        if (selected_cases[part].empty()) {
            continue;
        }
        for (Index line = 0; line < restricted.size(); ++line) {
            restricted[line] = restrict_coefficient(
                values, insert_zero_digit(line, selected_stride),
                selected_stride, subdivision_weights[part]);
        }
        if (!certify(restricted, selected_cases[part])) {
            return false;
        }
    }
    return true;
}

int main() try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    unsigned edges, width;
    if (!(std::cin >> edges >> width) || edges == 0 || edges > 17 ||
        width < 3 || width > 2 * edges + 2) {
        std::cerr << "Expected corner coefficients for 1 to 17 edges\n";
        return EXIT_FAILURE;
    }
    const std::size_t corners = std::size_t{1} << edges;
    std::size_t stride = 1;
    for (unsigned edge = 0; edge < edges; ++edge) {
        stride *= 3;
    }
    std::vector<std::vector<Count>> coefficients(width, std::vector<Count>(corners));
    for (std::size_t mask = 0; mask < corners; ++mask) {
        Count remaining = Count{1} << (edges + 1 + std::popcount(mask));
        for (auto& row : coefficients) {
            if (!(std::cin >> row[mask]) || row[mask] > remaining) {
                std::cerr << "Invalid coefficient in corner " << mask << '\n';
                return EXIT_FAILURE;
            }
            remaining -= row[mask];
        }
        if (remaining != 0) {
            std::cerr << "Incorrect diagonal count in corner " << mask << '\n';
            return EXIT_FAILURE;
        }
    }

    std::vector<Count> previous(stride), current(stride), next(stride);
    std::vector<Margin> margins(stride);
    evaluate(previous, coefficients[0]);
    evaluate(current, coefficients[1]);
    for (unsigned k = 1; k + 1 < width; ++k) {
        evaluate(next, coefficients[k + 1]);
        for (std::size_t i = 0; i < stride; ++i) {
            margins[i] = Margin{current[i]} * current[i] - Margin{previous[i]} * next[i];
        }
        interpolate(margins);
        std::vector<Index> negative;
        for (Index i = 0; i < stride; ++i) {
            if (margins[i] < 0) {
                negative.push_back(i);
            }
        }
        if (!certify(margins, negative)) {
            std::cerr << "Unresolved log-concavity margin at corank " << k << '\n';
            return 2;
        }
        previous.swap(current);
        current.swap(next);
    }
}
catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return EXIT_FAILURE;
}
