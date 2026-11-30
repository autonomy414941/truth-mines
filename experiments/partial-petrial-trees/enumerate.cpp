#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <initializer_list>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

constexpr int max_order = 33;
using Count = std::uint64_t;
using WideCount = unsigned __int128;

struct Polynomial {
    std::array<Count, max_order + 2> coefficients{};
    int degree = 0;

    static Polynomial one() {
        Polynomial result;
        result.coefficients[0] = 1;
        return result;
    }
};

Polynomial multiply(const Polynomial& left, const Polynomial& right) {
    Polynomial result;
    result.degree = left.degree + right.degree;
    for (int i = 0; i <= left.degree; ++i) {
        for (int j = 0; j <= right.degree; ++j) {
            result.coefficients[i + j] += left.coefficients[i] * right.coefficients[j];
        }
    }
    return result;
}

struct Branch {
    const Branch* first;
    const Branch* second;
    Polynomial all;
    Polynomial zero_at_root;
};

struct Products {
    Polynomial all = Polynomial::one();
    Polynomial zero_at_root = Polynomial::one();

    Products times(const Branch& branch) const {
        return {multiply(all, branch.all), multiply(zero_at_root, branch.zero_at_root)};
    }
};

Products products_of(std::initializer_list<const Branch*> branches) {
    Products result;
    for (const Branch* branch : branches) {
        if (branch != nullptr) {
            result = result.times(*branch);
        }
    }
    return result;
}

Branch join_at_new_root(const Products& products, const Branch* first = nullptr,
                        const Branch* second = nullptr) {
    Branch result{first, second, {}, {}};
    const auto& p = products.all;
    const auto& q = products.zero_at_root;
    auto& n = result.zero_at_root;
    auto& c = result.all;
    n.degree = std::max(p.degree - 1, q.degree);
    c.degree = std::max(n.degree, q.degree + 1);
    // N = Q + 2(P - Q)/x and C = N + xQ, with P[0] = Q[0].
    for (int i = 0; i <= c.degree; ++i) {
        n.coefficients[i] = q.coefficients[i] + 2 * (p.coefficients[i + 1] - q.coefficients[i + 1]);
        c.coefficients[i] = n.coefficients[i] + (i == 0 ? 0 : q.coefficients[i - 1]);
    }
    while (n.degree > 0 && n.coefficients[n.degree] == 0) {
        --n.degree;
    }
    return result;
}

// The children refer only to completed, smaller order buckets.
using Branches = std::array<std::vector<Branch>, max_order / 2 + 1>;

Branches make_branches(int limit) {
    Branches branches;
    branches[1].push_back(join_at_new_root({}));
    for (int order = 2; order <= limit; ++order) {
        for (const Branch& child : branches[order - 1]) {
            branches[order].push_back(join_at_new_root(products_of({&child}), &child));
        }
        for (int a = 1; a <= order - 1 - a; ++a) {
            const int b = order - 1 - a;
            for (std::size_t i = 0; i < branches[a].size(); ++i) {
                for (std::size_t j = a == b ? i : 0; j < branches[b].size(); ++j) {
                    const Branch* left = &branches[a][i];
                    const Branch* right = &branches[b][j];
                    branches[order].push_back(join_at_new_root(products_of({left, right}), left, right));
                }
            }
        }
    }
    return branches;
}

std::string encode_tree(std::initializer_list<const Branch*> branches) {
    std::string result = "(";
    for (const Branch* branch : branches) {
        if (branch != nullptr) {
            result += encode_tree({branch->first, branch->second});
        }
    }
    return result + ")";
}

bool fails_log_concavity(const Polynomial& polynomial) {
    const auto& c = polynomial.coefficients;
    for (int i = 1; i < polynomial.degree; ++i) {
        if (WideCount(c[i]) * c[i] < WideCount(c[i - 1]) * c[i + 1]) {
            return true;
        }
    }
    return false;
}

struct Result {
    Count trees = 0;
    Count failures = 0;
    std::string witness;

    void add(const Polynomial& polynomial, std::initializer_list<const Branch*> shape, bool list) {
        ++trees;
        if (fails_log_concavity(polynomial)) {
            ++failures;
            const std::string encoded = encode_tree(shape);
            if (witness.empty() || encoded < witness) {
                witness = encoded;
            }
        }
        if (list) {
            std::cout << encode_tree(shape);
            for (int i = 0; i <= polynomial.degree; ++i) {
                std::cout << '\t' << polynomial.coefficients[i];
            }
            std::cout << '\n';
        }
    }

    void merge(const Result& other) {
        trees += other.trees;
        failures += other.failures;
        if (!other.witness.empty() && (witness.empty() || other.witness < witness)) {
            witness = other.witness;
        }
    }
};

Result enumerate(int order, const Branches& branches, bool list) {
    Result result;
    if (order == 1) {
        result.add(branches[1][0].all, {}, list);
        return result;
    }

    // An edge centroid has two halves of equal order. Root at the first half.
    if (order % 2 == 0) {
        const auto& halves = branches[order / 2];
        #pragma omp parallel for schedule(dynamic, 32) if(!list)
        for (std::size_t i = 0; i < halves.size(); ++i) {
            Result batch;
            const Branch& left = halves[i];
            const auto prefix = products_of({left.first, left.second});
            for (std::size_t j = i; j < halves.size(); ++j) {
                const auto& right = halves[j];
                const auto root = join_at_new_root(prefix.times(right));
                batch.add(root.all, {left.first, left.second, &right}, list);
            }
            #pragma omp critical
            result.merge(batch);
        }
    }

    // A unique vertex centroid has two or three branches smaller than half.
    const int limit = (order - 1) / 2;
    for (int a = 1; a <= limit; ++a) {
        for (int b = a; b <= limit; ++b) {
            const int c = order - 1 - a - b;
            if (c != 0 && (c < b || c > limit)) {
                continue;
            }
            #pragma omp parallel for schedule(dynamic, 32) if(!list)
            for (std::size_t i = 0; i < branches[a].size(); ++i) {
                Result batch;
                const Branch& left = branches[a][i];
                for (std::size_t j = a == b ? i : 0; j < branches[b].size(); ++j) {
                    const Branch& middle = branches[b][j];
                    const auto prefix = products_of({&left, &middle});
                    if (c == 0) {
                        batch.add(join_at_new_root(prefix).all, {&left, &middle}, list);
                        continue;
                    }
                    for (std::size_t k = b == c ? j : 0; k < branches[c].size(); ++k) {
                        const Branch& right = branches[c][k];
                        const auto root = join_at_new_root(prefix.times(right));
                        batch.add(root.all, {&left, &middle, &right}, list);
                    }
                }
                #pragma omp critical
                result.merge(batch);
            }
        }
    }
    return result;
}

bool parse_order(std::string_view argument, int& order) {
    const auto* end = argument.data() + argument.size();
    const auto [position, error] = std::from_chars(argument.data(), end, order);
    return position == end && error == std::errc{} && order >= 1 && order <= max_order;
}

int main(int argc, char** argv) {
    const bool list = argc > 1 && std::string_view(argv[1]) == "--list";
    const int first = list ? 2 : 1;
    int start = 0;
    int end = 0;
    if (argc < first + 1 || argc > first + 2 || !parse_order(argv[first], start) ||
        (argc == first + 2 && (!parse_order(argv[first + 1], end) || end < start))) {
        std::cerr << "Usage: enumerate [--list] START [END] (orders 1 through " << max_order << ")\n";
        return 2;
    }
    if (end == 0) {
        end = start;
    }

    const auto branches = make_branches(end / 2);
    if (!list) {
        std::cout << "order,trees,non_log_concave,witness\n";
    }
    for (int order = start; order <= end; ++order) {
        const auto result = enumerate(order, branches, list);
        if (!list) {
            std::cout << order << ',' << result.trees << ',' << result.failures << ',' << result.witness << std::endl;
        }
    }
}
