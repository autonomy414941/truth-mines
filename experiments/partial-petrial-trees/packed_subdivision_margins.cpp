#include <gmpxx.h>

#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

using Coefficients = std::vector<std::uint64_t>;

static void encode(mpz_class& packed, const Coefficients& coefficients,
                   const std::vector<std::size_t>& exponents) {
    const std::size_t size = exponents.back() + 1;
    auto* limbs = mpz_limbs_write(packed.get_mpz_t(), size);
    std::fill_n(limbs, size, 0);
    for (std::size_t mask = 0; mask < coefficients.size(); ++mask) {
        limbs[exponents[mask]] = coefficients[mask];
    }
    mpz_limbs_finish(packed.get_mpz_t(), size);
}

static std::int64_t coefficient(const mpz_class& packed, std::size_t position) {
    const auto value = packed.get_mpz_t();
    return position < mpz_size(value) ? mpz_limbs_read(value)[position] : 0;
}

int main(int argc, char* argv[]) {
    static_assert(GMP_NUMB_BITS == 64);
    unsigned edges, width;
    if (argc != 2 || !(std::cin >> edges >> width) || edges == 0 || edges > 15 ||
        width < 3 || width > 2 * edges + 2) {
        std::cerr << "Expected a table file and corner coefficients for 1 to 15 edges\n";
        return EXIT_FAILURE;
    }
    const std::size_t corners = std::size_t{1} << edges;
    std::vector<Coefficients> by_corank(width, Coefficients(corners));
    for (std::size_t mask = 0; mask < corners; ++mask) {
        const std::uint64_t diagonals = std::uint64_t{1} << (edges + 1 + std::popcount(mask));
        std::uint64_t remaining = diagonals;
        for (auto& row : by_corank) {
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

    // Sum powers of three for the edges present in each corner.
    std::vector<std::size_t> exponents(corners);
    std::size_t stride = 1;
    for (std::size_t bit = 1; bit < corners; bit *= 2, stride *= 3) {
        for (std::size_t lower = 0; lower < bit; ++lower) {
            exponents[lower | bit] = exponents[lower] + stride;
        }
    }

    std::ofstream table(argv[1], std::ios::binary | std::ios::trunc);
    if (!table) {
        std::cerr << "Cannot open the margin table\n";
        return EXIT_FAILURE;
    }
    std::vector<std::int64_t> row(stride);
    std::vector<bool> negative(stride);
    mpz_class previous, current, next;
    mpz_class square, product;
    encode(previous, by_corank[0], exponents);
    encode(current, by_corank[1], exponents);
    // Each product coefficient is at most 2^(4*edges+2), so neither
    // product carries across limbs and signed differences fit in int64_t.
    for (unsigned k = 1; k + 1 < width; ++k) {
        encode(next, by_corank[k + 1], exponents);
        square = current * current;
        product = previous * next;
        for (std::size_t e = 0; e < stride; ++e) {
            row[e] = coefficient(square, e) - coefficient(product, e);
            negative[e] = negative[e] || row[e] < 0;
        }
        table.write(reinterpret_cast<const char*>(row.data()), row.size() * sizeof(row[0]));
        if (!table) {
            std::cerr << "Cannot write the margin table\n";
            return EXIT_FAILURE;
        }
        previous.swap(current);
        current.swap(next);
    }
    table.close();
    if (!table) {
        return EXIT_FAILURE;
    }
    // Each ternary digit identifies an intersection or symmetric difference edge.
    for (std::size_t e = 0; e < stride; ++e) {
        if (!negative[e]) {
            continue;
        }
        std::size_t common = 0, different = 0, digits = e;
        for (std::size_t bit = 1; digits != 0; bit *= 2, digits /= 3) {
            if (digits % 3 == 1) {
                different |= bit;
            } else if (digits % 3 == 2) {
                common |= bit;
            }
        }
        std::cout << common << ' ' << different << '\n';
    }
    return std::cout.flush() ? EXIT_SUCCESS : EXIT_FAILURE;
}
