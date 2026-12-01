#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string_view>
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

using Grid = std::array<Margin, 9>;
constexpr std::size_t case_count = subdivision_weights.size();
using SplitCases = std::array<std::vector<Index>, case_count * case_count>;

struct Workspace {
    unsigned free_edges;
    std::size_t size = 1;
    std::vector<Count> corners;
    std::array<std::vector<Count>, 3> rows;

    explicit Workspace(unsigned edges) : free_edges(edges), corners(std::size_t{1} << edges) {
        for (unsigned edge = 0; edge < edges; ++edge) {
            size *= 3;
        }
        for (auto& row : rows) {
            row.resize(size);
        }
    }

    // Each fixed edge is evaluated at (1,0), (1,1), or (0,1).
    void add_evaluation(std::vector<Margin>& output, const std::vector<std::vector<Count>>& data,
                        unsigned corank, const std::array<unsigned, 3>& points,
                        unsigned axes, Margin multiplier) {
        std::array<unsigned, 8> blocks{};
        unsigned block_count = 1;
        for (unsigned axis = 0; axis < axes; ++axis) {
            const unsigned bit = 1u << axis;
            if (points[axis] == 1) {
                for (unsigned i = 0; i < block_count; ++i) {
                    blocks[i + block_count] = blocks[i] | bit;
                }
                block_count *= 2;
            } else if (points[axis] == 2) {
                for (unsigned i = 0; i < block_count; ++i) {
                    blocks[i] |= bit;
                }
            }
        }
        for (unsigned j = 0; j < 3; ++j) {
            const auto& input = data[corank + j - 1];
            const auto first = input.begin() + (std::size_t{blocks[0]} << free_edges);
            std::copy_n(first, corners.size(), corners.begin());
            for (unsigned b = 1; b < block_count; ++b) {
                const Count* extra = input.data() + (std::size_t{blocks[b]} << free_edges);
                for (std::size_t i = 0; i < corners.size(); ++i) {
                    corners[i] += extra[i];
                }
            }
            evaluate(rows[j], corners);
        }
        for (std::size_t i = 0; i < size; ++i) {
            const Margin value = Margin{rows[1][i]} * rows[1][i] - Margin{rows[0][i]} * rows[2][i];
            output[i] += multiplier * value;
        }
    }
};

static void interpolate_split_edges(Grid& values) {
    for (unsigned y = 0; y < 3; ++y) {
        values[1 + 3 * y] -= values[3 * y] + values[2 + 3 * y];
    }
    for (unsigned x = 0; x < 3; ++x) {
        values[x + 3] -= values[x] + values[x + 6];
    }
}

static void check_partition(const std::vector<std::vector<Count>>& data, unsigned corank,
                            unsigned edges, Workspace& workspace, SplitCases& residual,
                            bool compare_dense) {
    std::array<std::vector<Margin>, 9> slices;
    for (auto& slice : slices) {
        slice.resize(workspace.size);
    }
    std::vector<Margin> reference;
    if (compare_dense) {
        Workspace dense(edges);
        reference.resize(dense.size);
        dense.add_evaluation(reference, data, corank, {}, 0, 1);
        interpolate(reference);
    }

    // The third edge is only used for tiling. Its three coefficient blocks
    // remain part of each unrestricted tensor passed to the recursive check.
    for (unsigned z = 0; z < 3; ++z) {
        for (unsigned y = 0; y < 3; ++y) {
            for (unsigned x = 0; x < 3; ++x) {
                auto& slice = slices[x + 3 * y];
                std::fill(slice.begin(), slice.end(), Margin{0});
                workspace.add_evaluation(slice, data, corank, {z, x, y}, 3, 1);
                if (z == 1) {
                    workspace.add_evaluation(slice, data, corank, {0, x, y}, 3, -1);
                    workspace.add_evaluation(slice, data, corank, {2, x, y}, 3, -1);
                }
                interpolate(slice);
            }
        }

        for (std::size_t i = 0; i < workspace.size; ++i) {
            Grid coefficients;
            for (unsigned j = 0; j < slices.size(); ++j) {
                coefficients[j] = slices[j][i];
            }
            interpolate_split_edges(coefficients);
            const Index index = static_cast<Index>(z * workspace.size + i);
            if (!reference.empty()) {
                for (unsigned j = 0; j < coefficients.size(); ++j) {
                    if (coefficients[j] != reference[index + (3 * workspace.size) * j]) {
                        throw std::logic_error("Tiled margin disagrees with dense interpolation");
                    }
                }
            }
            if (std::all_of(coefficients.begin(), coefficients.end(),
                            [](Margin value) { return value >= 0; })) {
                continue;
            }
            std::array<Margin, 3> contracted{};
            for (unsigned y_case = 0; y_case < subdivision_weights.size(); ++y_case) {
                const auto& wy = subdivision_weights[y_case];
                for (unsigned x = 0; x < 3; ++x) {
                    contracted[x] = wy[0] * coefficients[x] + wy[1] * coefficients[x + 3]
                                  + wy[2] * coefficients[x + 6];
                }
                for (unsigned x_case = 0; x_case < subdivision_weights.size(); ++x_case) {
                    const auto& wx = subdivision_weights[x_case];
                    if (wx[0] * contracted[0] + wx[1] * contracted[1]
                        + wx[2] * contracted[2] < 0) {
                        residual[x_case + case_count * y_case].push_back(index);
                    }
                }
            }
        }
    }
}

static std::array<Margin, 3> evaluation_weights(const Weights& weights) {
    const auto [a, b, c] = weights;
    return {Margin{a} - b, Margin{b}, Margin{c} - b};
}

static bool check_remaining(const std::vector<std::vector<Count>>& data, unsigned corank,
                            unsigned edges, const SplitCases& residual) {
    Workspace workspace(edges - 2);
    std::vector<Margin> margins(workspace.size);
    for (unsigned part = 0; part < residual.size(); ++part) {
        if (residual[part].empty()) {
            continue;
        }
        std::fill(margins.begin(), margins.end(), Margin{0});
        const auto wx = evaluation_weights(subdivision_weights[part % case_count]);
        const auto wy = evaluation_weights(subdivision_weights[part / case_count]);
        for (unsigned y = 0; y < 3; ++y) {
            for (unsigned x = 0; x < 3; ++x) {
                if (wx[x] != 0 && wy[y] != 0) {
                    workspace.add_evaluation(margins, data, corank, {x, y, 0}, 2, wx[x] * wy[y]);
                }
            }
        }
        interpolate(margins);
        std::vector<Index> negative;
        for (Index i = 0; i < margins.size(); ++i) {
            if (margins[i] < 0) {
                negative.push_back(i);
            }
        }
        if (negative != residual[part]) {
            throw std::logic_error("Restricted negative coefficients disagree across scans");
        }
        if (!certify(margins, negative)) {
            std::cerr << "Unresolved log-concavity margin at corank " << corank << ", cases " << part % case_count
                      << " and " << part / case_count << '\n';
            return false;
        }
    }
    return true;
}

static int check_dense(const std::vector<std::vector<Count>>& coefficients, unsigned edges) {
    std::size_t stride = 1;
    for (unsigned edge = 0; edge < edges; ++edge) {
        stride *= 3;
    }
    std::vector<Count> previous(stride), current(stride), next(stride);
    std::vector<Margin> margins(stride);
    evaluate(previous, coefficients[0]);
    evaluate(current, coefficients[1]);
    for (unsigned k = 1; k + 1 < coefficients.size(); ++k) {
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
    return EXIT_SUCCESS;
}

static int check_split(const std::vector<std::vector<Count>>& coefficients, unsigned edges,
                       bool compare_dense) {
    for (unsigned k = 1; k + 1 < coefficients.size(); ++k) {
        SplitCases residual;
        {
            Workspace workspace(edges - 3);
            check_partition(coefficients, k, edges, workspace, residual, compare_dense);
        }
        const bool pending = std::any_of(residual.begin(), residual.end(),
                                         [](const auto& indices) { return !indices.empty(); });
        if (pending && !check_remaining(coefficients, k, edges, residual)) {
            return 2;
        }
        if (!compare_dense) {
            std::cout << "Certified corank " << k << std::endl;
        }
    }
    return EXIT_SUCCESS;
}

int main(int argc, char** argv) try {
    const std::string_view mode = argc == 2 ? argv[1] : "";
    const bool compare_dense = mode == "--compare-dense";
    const bool split = mode == "--split" || compare_dense;
    if (argc != 1 && !split) {
        throw std::invalid_argument("Usage: tensor_subdivision_margins [--split | --compare-dense]");
    }
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    unsigned edges, width;
    const unsigned min_edges = split ? 3 : 1;
    const unsigned max_edges = compare_dense ? 11 : (split ? 19 : 17);
    if (!(std::cin >> edges >> width) || edges < min_edges || edges > max_edges ||
        width < 3 || width > 2 * edges + 2) {
        std::cerr << "Expected corner coefficients for " << min_edges
                  << " to " << max_edges << " edges\n";
        return EXIT_FAILURE;
    }
    const std::size_t corners = std::size_t{1} << edges;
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

    return split ? check_split(coefficients, edges, compare_dense)
                 : check_dense(coefficients, edges);
}
catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return EXIT_FAILURE;
}
