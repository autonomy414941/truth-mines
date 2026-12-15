#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <queue>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;

struct Node {
    std::array<int, 2> next{-1, -1};
    int suffix = 0;
    unsigned rejects = 0;
};

class ForbiddenLoops {
    int limit;
    int stride;
    std::vector<bool> visited;
    std::vector<int> letters;
    std::vector<Node> nodes{1};
    std::uint64_t loops = 0;

    void forbid(unsigned mask = 3) {
        int state = 0;
        for (int bit : letters) {
            int target = nodes[state].next[bit];
            if (target < 0) {
                target = nodes.size();
                nodes[state].next[bit] = target;
                nodes.emplace_back();
            }
            state = target;
        }
        nodes[state].rejects |= mask;
    }

    void search(int x, int y, bool horizontal, bool last_turn, int steps) {
        if (steps + std::abs(x) + std::abs(y) > limit) return;
        if (x == 0 && y == 0) {
            forbid();
            ++loops;
            return;
        }
        int index = (x + limit) * stride + y + limit;
        if (visited[index] || steps == limit) return;
        visited[index] = true;
        for (int turn = 0; turn <= int(!last_turn); ++turn) {
            bool next_horizontal = horizontal != bool(turn);
            int dx = next_horizontal ? ((y % 2 == 0) ? 1 : -1) : 0;
            int dy = next_horizontal ? 0 : ((x % 2 == 0) ? 1 : -1);
            letters.push_back(turn);
            search(x + dx, y + dy, next_horizontal, turn, steps + 1);
            letters.pop_back();
        }
        visited[index] = false;
    }

public:
    ForbiddenLoops(int length, const char* templates)
        : limit(length), stride(2 * length + 1), visited(stride * stride) {
        letters = {1, 1};
        forbid();
        letters.clear();
        search(1, 0, true, false, 1);
        if (templates) {
            std::ifstream input(templates);
            if (!input) throw std::runtime_error("cannot open signed templates");
            std::string pattern;
            while (input >> pattern) {
                letters.clear();
                int last = -1, position = -1;
                for (int i = 0; i < static_cast<int>(pattern.size()); ++i) {
                    char token = pattern[i];
                    if (token < '0' || token > '2') throw std::runtime_error("invalid letter");
                    letters.push_back(token != '0');
                    if (token == '0') continue;
                    int sign = token == '1';  // Concave.
                    if (last >= 0) {
                        int gap = i - position;
                        if (gap < 2 || (sign == last) != bool(gap % 2))
                            throw std::runtime_error("inconsistent signed word");
                    }
                    last = sign;
                    position = i;
                }
                if (last < 0) throw std::runtime_error("unsigned straight word in templates");
                forbid(1U << last);
            }
            if (!input.eof()) throw std::runtime_error("error reading signed templates");
        }
        std::queue<int> pending;
        for (int& child : nodes[0].next) {
            if (child < 0) child = 0;
            else pending.push(child);
        }
        while (!pending.empty()) {
            int source = pending.front();
            pending.pop();
            const int suffix = nodes[source].suffix;
            nodes[source].rejects |= nodes[suffix].rejects;
            for (int bit : {0, 1}) {
                int& child = nodes[source].next[bit];
                if (child < 0) child = nodes[suffix].next[bit];
                else {
                    nodes[child].suffix = nodes[suffix].next[bit];
                    pending.push(child);
                }
            }
        }
    }
    int advance(int state, int letter, bool last_concave) const {
        int dest = nodes[state].next[letter];
        return (nodes[dest].rejects & (1U << last_concave)) ? -1 : dest;
    }
    int size() const { return nodes.size(); }
    Word count() const { return loops; }
};

// Gap is the number of edges since the last turn at decision time.
// Categories 4 and 5 represent all even and odd gaps >=4.
struct History {
    int gap;
    bool concave;
    bool previous_two;
    int code() const { return ((gap - 1) * 2 + concave) * 2 + previous_two; }
    static History decode(int code) {
        return {code / 4 + 1, bool((code / 2) % 2), bool(code % 2)};
    }
    History straight() const { return {gap == 5 ? 4 : gap + 1, concave, previous_two}; }
    History turn() const { return {1, bool(concave ^ (gap % 2 == 0)), gap == 2}; }
    int weight_power() const {
        if (!concave || gap == 3) return 0;
        return (previous_two && gap == 2) ? 1 : 2;
    }
};

struct Row {
    int straight, turn, power;
};

std::vector<Row> build(const ForbiddenLoops& loops) {
    std::vector<int> index(static_cast<std::size_t>(loops.size()) * 20, -1);
    std::vector<int> keys;
    auto intern = [&](int node, History h) {
        if (node < 0) return -1;
        int key = node * 20 + h.code();
        if (index.at(key) < 0) {
            index[key] = keys.size();
            keys.push_back(key);
        }
        return index[key];
    };
    for (bool sign : {false, true})
        for (bool previous_two : {false, true})
            intern(0, {1, sign, previous_two});
    std::vector<Row> rows;
    for (std::size_t i = 0; i < keys.size(); ++i) {
        int node = keys[i] / 20;
        History h = History::decode(keys[i] % 20);
        int straight = intern(loops.advance(node, 0, h.concave), h.straight());
        int turn = h.gap == 1 ? -1 : intern(loops.advance(node, 1, h.turn().concave), h.turn());
        rows.push_back({straight, turn, h.weight_power()});
    }
    return rows;
}

int main(int argc, char** argv) {
    if (argc != 8 && argc != 9) {
        std::cerr << "Usage: verify loop-length weight-num weight-den rate-num rate-den steps scale-bits [verified-templates]\n";
        return 2;
    }
    try {
        int length = std::stoi(argv[1]), steps = std::stoi(argv[6]), bits = std::stoi(argv[7]);
        Word a = std::stoull(argv[2]), b = std::stoull(argv[3]);
        Word c = std::stoull(argv[4]), d = std::stoull(argv[5]);
        if (length < 2 || length > 48 || steps < 1 || steps > 100000 || bits < 5 || bits > 55
                || a == 0 || a > b || b > 100000 || d == 0 || c <= d || c > 100000)
            throw std::invalid_argument("invalid parameters");
        ForbiddenLoops loops(length, argc == 9 ? argv[8] : nullptr);
        if (loops.size() > std::numeric_limits<int>::max() / 20)
            throw std::runtime_error("automaton too large");
        auto rows = build(loops);
        std::cout << "loops " << loops.count() << " trie " << loops.size()
                  << " states " << rows.size() << std::endl;
        Word scale = Word{1} << bits;
        std::vector<Word> x(rows.size() + 1, scale), y(x.size()), snapshot;
        x.back() = 0;
        for (auto& row : rows) {
            if (row.straight < 0) row.straight = rows.size();
            if (row.turn < 0) row.turn = rows.size();
        }
        using Wide = __uint128_t;
        const std::array<Word, 3> weight{b*b, a*b, a*a};
        const Word denom = b*b*c;
        for (int j = 0; j < steps; ++j) {
            if (j % 16 == 0) snapshot = x;
            for (std::size_t i = 0; i < rows.size(); ++i) {
                const auto& row = rows[i];
                Wide num = (Wide(b*b)*x[row.straight] + Wide(weight[row.power])*x[row.turn])*d;
                Wide next = (num + denom - 1) / denom;
                if (next >= (Wide{1} << 63)) throw std::overflow_error("upper iteration exceeded limit");
                y[i] = static_cast<Word>(next);
            }
            x.swap(y);
            if ((j+1) % 16 == 0) {
                Word margin = std::numeric_limits<Word>::max();
                for (std::size_t i = 0; i < rows.size(); ++i) {
                    if (snapshot[i] == 0 && x[i] == 0) continue;
                    if (x[i] >= snapshot[i]) { margin = 0; break; }
                    margin = std::min(margin, snapshot[i] - x[i]);
                }
                if (margin) {
                    std::cout << "accepted block " << j-15 << ' ' << j+1 << " minimum decrease " << margin << '\n';
                    return 0;
                }
            }
        }
        std::cout << "inconclusive\n";
        return 1;
    } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 2; }
}
