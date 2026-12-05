#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {

constexpr int max_order = 15;
using Mask = unsigned;
using Square = std::array<std::array<Mask, max_order>, max_order>;
using Profile = std::array<int, max_order>;

constexpr Mask bit(int index) { return Mask{1} << index; }
constexpr Mask first(int count) { return bit(count) - 1; }

bool matches(const Square& square, Mask rows, Mask columns, Mask symbols) {
    if (rows == 0) return true;

    int best_row = 0;
    Mask best_choices = 0;
    int best_count = max_order + 1;
    for (Mask pending = rows; pending; pending &= pending - 1) {
        int row = std::countr_zero(pending);
        Mask choices = 0;
        for (Mask available = columns; available; available &= available - 1) {
            int column = std::countr_zero(available);
            if (square[row][column] & symbols) choices |= bit(column);
        }
        int count = std::popcount(choices);
        if (count == 0) return false;
        if (count < best_count) {
            best_row = row;
            best_choices = choices;
            best_count = count;
        }
    }
    for (Mask options = best_choices; options; options &= options - 1) {
        int column = std::countr_zero(options);
        if (matches(square, rows ^ bit(best_row), columns ^ bit(column),
                    symbols ^ square[best_row][column])) {
            return true;
        }
    }
    return false;
}

void fixed_squares(Square& square, int row, int size, std::vector<Square>& result) {
    if (row == size) {
        result.push_back(square);
        return;
    }

    std::array<Mask, max_order> used{};
    for (int column = 0; column < size; ++column)
        for (int previous = 0; previous < row; ++previous)
            used[column] |= square[previous][column];

    auto& entries = square[row];
    for (int column = 0; column < size; ++column) entries[column] = bit(column);
    do {
        bool legal = true;
        for (int column = 0; column < size; ++column)
            if (entries[column] & used[column]) legal = false;
        if (legal) fixed_squares(square, row + 1, size, result);
    } while (std::next_permutation(entries.begin(), entries.begin() + size));
}

struct Outside {
    int prime;
    int fixed;
    int order() const { return prime + fixed; }
    int mod(int x) const { return (x + prime) % prime; }

    Square build(const Profile& values) const {
        Mask used_symbol_shift = 0;
        Mask used_column_shift = 0;
        for (int d = 0; d < prime; ++d) {
            if (values[d] < 0) continue;
            used_symbol_shift |= bit(values[d]);
            used_column_shift |= bit(mod(values[d] - d));
        }
        std::vector<int> row_labels, column_labels, symbol_labels;
        for (int i = 0; i < prime; ++i) {
            if (!(used_column_shift & bit(i))) row_labels.push_back(i);
            if (!(used_symbol_shift & bit(i))) column_labels.push_back(i);
            if (values[i] < 0) symbol_labels.push_back(i);
        }
        if (int(row_labels.size()) != fixed || int(column_labels.size()) != fixed ||
            int(symbol_labels.size()) != fixed) {
            throw std::runtime_error("bad orbit profile");
        }

        Square square{};
        for (int row = 0; row < prime; ++row) {
            for (int column = 0; column < prime; ++column) {
                int d = mod(column - row);
                int value = values[d];
                square[row][column] = value >= 0
                    ? bit(mod(row + value))
                    : bit(prime + int(std::find(symbol_labels.begin(), symbol_labels.end(), d)
                                      - symbol_labels.begin()));
            }
            for (int i = 0; i < fixed; ++i) {
                square[row][prime + i] = bit(mod(row + column_labels[i]));
                square[prime + i][row] = bit(mod(row + row_labels[i]));
            }
        }

        for (int i = 0; i < order(); ++i) {
            Mask row = 0, column = 0;
            for (int j = 0; j < order(); ++j) {
                row |= square[i][j];
                column |= square[j][i];
            }
            Mask expected = first(i < prime ? order() : prime);
            if (row != expected || column != expected)
                throw std::runtime_error("outside cells are inconsistent");
        }
        return square;
    }
};

using HoleMask = std::uint64_t;

struct FixedCase {
    Square square;
    HoleMask near;
};

class ProfileCensus {
public:
    explicit ProfileCensus(Outside shape) : shape(shape) {
        std::vector<Square> subsquares;
        Square scratch{};
        fixed_squares(scratch, 0, shape.fixed, subsquares);
        subsquare_count = subsquares.size();
        unsigned all = first(shape.fixed);
        for (const auto& square : subsquares) {
            if (matches(square, all, all, all)) continue;
            HoleMask near = 0;
            if (shape.fixed == 4) {
                for (int r = 0; r < 4; ++r)
                    for (int c = 0; c < 4; ++c)
                        for (int s = 0; s < 4; ++s)
                            if (matches(square, all ^ bit(r), all ^ bit(c), all ^ bit(s)))
                                near |= HoleMask{1} << (16 * r + 4 * c + s);
            }
            fixed_cases.push_back({square, near});
            near_types.push_back(near);
        }
        std::ranges::sort(near_types);
        near_types.erase(std::unique(near_types.begin(), near_types.end()), near_types.end());
    }

    void run(std::uint64_t expected_profiles, std::uint64_t expected_subsquares) {
        Profile values;
        values.fill(-1);
        values[0] = 0;
        for (int v = 2; v < shape.prime; ++v) {
            values[1] = v;
            enumerate(values, 2, shape.prime - shape.fixed - 2,
                      bit(0) | bit(v), bit(0) | bit(v - 1));
        }
        std::cout << "Profiles: " << profile_count
                  << ", fixed squares: " << subsquare_count
                  << ", combinations: " << profile_count * subsquare_count
                  << ", full-search fallbacks: " << fallback_count << '\n';
        if (profile_count != expected_profiles || subsquare_count != expected_subsquares)
            throw std::runtime_error("unexpected census count");
    }

private:
    Outside shape;
    std::vector<FixedCase> fixed_cases;
    std::vector<HoleMask> near_types;
    std::uint64_t profile_count = 0;
    std::uint64_t subsquare_count = 0;
    std::uint64_t fallback_count = 0;

    void check(const Profile& values) {
        Square outside = shape.build(values);
        HoleMask covered = 0;
        if (shape.fixed == 4) {
            Mask moving = first(shape.prime);
            // First try holes useful to the most remaining fixed-square types.
            auto remaining = near_types;
            while (!remaining.empty()) {
                HoleMask choices = 0;
                for (auto near : remaining) choices |= near;
                if (!choices) break;
                int best = 0, best_count = 0;
                for (; choices; choices &= choices - 1) {
                    int i = std::countr_zero(choices);
                    HoleMask hole = HoleMask{1} << i;
                    int count = std::ranges::count_if(remaining, [hole](auto near) {
                        return near & hole;
                    });
                    if (count > best_count) {
                        best = i;
                        best_count = count;
                    }
                }
                const auto hole = HoleMask{1} << best;
                int r = best / 16, c = best / 4 % 4, s = best % 4;
                if (matches(outside, moving | bit(shape.prime + r),
                            moving | bit(shape.prime + c), moving | bit(shape.prime + s))) {
                    covered |= hole;
                    std::erase_if(remaining, [hole](auto near) { return near & hole; });
                } else {
                    for (auto& near : remaining) near &= ~hole;
                }
            }
            if (remaining.empty()) return;
        }
        Mask all = first(shape.order());
        for (const auto& fixed : fixed_cases) {
            if (fixed.near & covered) continue;
            if (shape.fixed == 4) ++fallback_count;
            for (int i = 0; i < shape.fixed; ++i)
                for (int j = 0; j < shape.fixed; ++j)
                    outside[shape.prime + i][shape.prime + j] = fixed.square[i][j] << shape.prime;
            if (!matches(outside, all, all, all))
                throw std::runtime_error("square has no transversal");
        }
    }

    void enumerate(Profile& values, int d, int remaining, Mask used_v, Mask used_w) {
        if (remaining == 0) {
            check(values);
            ++profile_count;
            return;
        }
        if (shape.prime - d < remaining) return;

        enumerate(values, d + 1, remaining, used_v, used_w);
        for (int v = 0; v < shape.prime; ++v) {
            Mask vb = bit(v), wb = bit(shape.mod(v - d));
            if ((used_v & vb) || (used_w & wb)) continue;
            values[d] = v;
            enumerate(values, d + 1, remaining - 1, used_v | vb, used_w | wb);
            values[d] = -1;
        }
    }
};

void check_maximal_subsquare(int holes) {
    constexpr Outside shape{7, 6};
    Profile values;
    values.fill(-1);
    values[0] = 0;
    Square outside = shape.build(values);
    std::vector<Mask> selections;
    for (Mask selected = 0; selected <= first(shape.fixed); ++selected)
        if (std::popcount(selected) == holes)
            selections.push_back(first(shape.prime) | (selected << shape.prime));

    int proved = 0, missing = 0;
    for (Mask rows : selections)
        for (Mask columns : selections)
            for (Mask symbols : selections)
                if (matches(outside, rows, columns, symbols)) ++proved;
                else ++missing;
    std::cout << "Maximal subsquare: " << proved << " proved, " << missing << " missing\n";
    if (missing) throw std::runtime_error("not every hole pattern extends");
}

}  // namespace

int main(int argc, char** argv) {
    using namespace std::string_view_literals;
    if (argc == 2) {
        try {
            auto selected = std::string_view(argv[1]);
            if (selected == "seven-four"sv) ProfileCensus({7, 4}).run(85, 576);
            else if (selected == "eleven-two"sv) ProfileCensus({11, 2}).run(403092, 2);
            else if (selected == "eleven-four"sv) ProfileCensus({11, 4}).run(1343286, 576);
            else if (selected == "thirteen-two"sv) ProfileCensus({13, 2}).run(16273235, 2);
            else if (selected == "maximal-subsquare"sv) check_maximal_subsquare(3);
            else if (selected == "--negative-control"sv) check_maximal_subsquare(1);
            else return 2;
            return 0;
        } catch (const std::exception& error) {
            std::cerr << error.what() << '\n';
            return 1;
        }
    }
    std::cerr << "Choose an orbit case or --negative-control\n";
    return 2;
}
