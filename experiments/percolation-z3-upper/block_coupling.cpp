#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
using Traces = std::array<int, 6>;
using Outcomes = std::array<double, 32>;

struct Block {
    std::vector<Mask> neighbours;
    std::array<Mask, 6> faces{};
    Traces full{};
    Mask active = 0;

    explicit Block(const std::array<int, 3>& dims, int edge_sites = -1) {
        auto index = [&](int x, int y, int z) {
            return x * dims[1] * dims[2] + y * dims[2] + z;
        };
        neighbours.resize(dims[0] * dims[1] * dims[2]);
        for (int x = 0; x < dims[0]; ++x) {
            for (int y = 0; y < dims[1]; ++y) {
                for (int z = 0; z < dims[2]; ++z) {
                    const int site = index(x, y, z);
                    const std::array<int, 3> point{x, y, z};
                    int boundary_axes = 0;
                    int interior_axis = 0;
                    for (int axis = 0; axis < 3; ++axis) {
                        if (point[axis] == 0 || point[axis] == dims[axis] - 1) {
                            ++boundary_axes;
                        } else {
                            interior_axis = axis;
                        }
                    }
                    if (edge_sites >= 0 && (boundary_axes == 3
                        || (boundary_axes == 2 &&
                            (edge_sites & (1 << (2 * interior_axis + point[interior_axis] - 1))) == 0))) {
                        continue;
                    }
                    active |= Mask{1} << site;
                    for (int axis = 0; axis < 3; ++axis) {
                        for (int side = 0; side < 2; ++side) {
                            const int face = 2 * axis + side;
                            if (point[axis] == side * (dims[axis] - 1)) {
                                faces[face] |= Mask{1} << site;
                            } else {
                                auto adjacent = point;
                                adjacent[axis] += 2 * side - 1;
                                neighbours[site] |= Mask{1} << index(adjacent[0], adjacent[1], adjacent[2]);
                            }
                        }
                    }
                }
            }
        }
        for (int face = 0; face < 6; ++face) {
            full[face] = (1 << std::popcount(faces[face])) - 1;
        }
    }

    int trace(Mask component, int face) const {
        if ((component & faces[face]) == 0) {
            return 0;
        }
        unsigned result = 0;
        unsigned bit = 1;
        for (Mask rest = faces[face]; rest != 0; rest &= rest - 1, bit <<= 1) {
            if ((component & (rest & -rest)) != 0) {
                result |= bit;
            }
        }
        return result;
    }

    std::vector<Mask> components(Mask open, int minimum) const {
        std::vector<Mask> result;
        while (open != 0) {
            Mask pending = open & -open;
            Mask component = 0;
            while (pending != 0) {
                const int site = std::countr_zero(pending);
                const Mask bit = Mask{1} << site;
                open ^= bit;
                component |= bit;
                pending = (pending ^ bit) | (neighbours[site] & open);
            }
            if (std::popcount(component) >= minimum) {
                result.push_back(component);
            }
        }
        return result;
    }
};

using Histograms = std::array<std::vector<double>, 6>;
using Laws = std::array<std::vector<Outcomes>, 6>;

std::vector<Mask> samples(const Block& block, int count, double p) {
    std::mt19937_64 rng(170079);
    std::bernoulli_distribution open(p);
    std::vector<Mask> result(count, 0);
    for (auto& mask : result) {
        for (unsigned site = 0; site < block.neighbours.size(); ++site) {
            if (open(rng)) {
                mask |= Mask{1} << site;
            }
        }
        mask &= block.active;
    }
    return result;
}

void collect_upsets(int outcome, std::uint32_t mask, std::vector<std::uint32_t>& result) {
    if (outcome < 0) {
        result.push_back(mask);
        return;
    }
    collect_upsets(outcome - 1, mask, result);
    for (int bit = 1; bit < 32; bit <<= 1) {
        if ((outcome & bit) == 0 && (mask & (std::uint32_t{1} << (outcome | bit))) == 0) {
            return;
        }
    }
    collect_upsets(outcome - 1, mask | (std::uint32_t{1} << outcome), result);
}

struct Upset {
    std::uint32_t mask;
    std::size_t parent;
    int first_outcome;
};

std::vector<Upset> all_upsets() {
    std::vector<std::uint32_t> masks;
    collect_upsets(31, 0, masks);
    std::ranges::sort(masks);
    if (masks.size() != 7581 || std::adjacent_find(masks.begin(), masks.end()) != masks.end()
        || masks.front() != 0 || masks.back() != UINT32_MAX) {
        throw std::logic_error("unexpected up-set list");
    }
    masks.pop_back();
    std::unordered_map<std::uint32_t, std::size_t> index;
    std::vector<Upset> result;
    for (std::uint32_t mask : masks) {
        const std::size_t parent = mask == 0 ? 0 : index.at(mask & (mask - 1));
        const int outcome = mask == 0 ? 0 : std::countr_zero(mask);
        index.emplace(mask, result.size());
        result.push_back({mask, parent, outcome});
    }
    return result;
}

struct Minimum {
    double margin = 1;
    int entry = -1;
    int footprint = 0;
    std::uint32_t event = 0;

    void update(double value, int face, int in, std::uint32_t mask) {
        if (value < margin) {
            margin = value;
            entry = face;
            footprint = in;
            event = mask;
        }
    }
};

struct Qualification {
    int sites;
    int face_contacts;
    int faces;
    int corner_far_faces = 0;
    bool edge_footprints = false;
};

struct EntryRestriction {
    int footprint;
    int far_faces;
    int minimum;
};

std::vector<EntryRestriction> entry_restrictions(const Block& block, int entry, const Qualification& minimum) {
    std::vector<EntryRestriction> result;
    if (minimum.corner_far_faces == 0 && !minimum.edge_footprints) {
        return result;
    }
    std::array<int, 16> opposite{};
    int index = 0;
    for (Mask remaining = block.faces[entry]; remaining != 0; remaining &= remaining - 1, ++index) {
        const Mask site = remaining & -remaining;
        for (int face = 0; face < 6; ++face) {
            if ((block.faces[face ^ 1] & site) != 0) {
                opposite[index] |= 1 << face;
            }
        }
    }

    for (int footprint = 1; footprint <= block.full[entry]; ++footprint) {
        int far = 63;
        for (unsigned bits = footprint; bits != 0; bits &= bits - 1) {
            far &= opposite[std::countr_zero(bits)];
        }
        const auto count = std::popcount(static_cast<unsigned>(far));
        if (count == 3 && minimum.corner_far_faces > 0) {
            result.push_back({footprint, far, minimum.corner_far_faces});
        } else if (count == 2 && minimum.edge_footprints) {
            result.push_back({footprint, far, 1});
        }
    }
    return result;
}

bool accepts_entry(const Traces& traces, int far, int minimum) {
    int reached = 0;
    for (int face = 0; face < 6; ++face) {
        reached += (far & (1 << face)) != 0 && traces[face] != 0;
    }
    return reached >= minimum;
}

struct Candidate {
    Traces traces;
    double score;
};

std::vector<Candidate> candidates(const Block& block, Mask open, const Qualification& minimum, const Histograms* hit,
                                  int entry = -1, double size_weight = 1) {
    std::vector<Candidate> result;
    for (Mask component : block.components(open, minimum.sites)) {
        Traces traces;
        for (int face = 0; face < 6; ++face) {
            traces[face] = block.trace(component, face);
        }
        int qualifying_faces = 0;
        double score = size_weight * std::popcount(component);
        for (int face = 0; face < 6; ++face) {
            const int contacts = std::popcount(static_cast<unsigned>(traces[face]));
            if (contacts < minimum.face_contacts) {
                traces[face] = 0;
            } else {
                ++qualifying_faces;
            }
            if (hit == nullptr) {
                score += contacts / 128.0;
            } else if (face != entry) {
                score += (*hit)[face ^ 1][traces[face]];
            }
        }
        if (qualifying_faces >= minimum.faces) {
            result.push_back({traces, score});
        }
    }
    std::stable_sort(result.begin(), result.end(), [](const Candidate& a, const Candidate& b) {
        return a.score > b.score;
    });
    return result;
}

Histograms hit_probabilities(const Block& block, const std::vector<Mask>& states, const Qualification& minimum, bool adaptive) {
    Histograms histograms, penalties;
    std::array<std::vector<EntryRestriction>, 6> restrictions;
    for (int face = 0; face < 6; ++face) {
        histograms[face].resize(block.full[face] + 1);
        penalties[face].resize(block.full[face] + 1);
        restrictions[face] = entry_restrictions(block, face, minimum);
    }
    for (Mask open : states) {
        auto options = candidates(block, open, minimum, nullptr);
        Traces united{};
        for (const auto& option : options) {
            for (int face = 0; face < 6; ++face) {
                united[face] |= option.traces[face];
            }
            if (!adaptive) {
                break;
            }
        }
        for (int face = 0; face < 6; ++face) {
            ++histograms[face][united[face]];
            for (const auto& [footprint, far, required] : restrictions[face]) {
                if ((united[face] & footprint) != 0 && !accepts_entry(united, far, required)) {
                    ++penalties[face][footprint];
                }
            }
        }
    }
    for (int face = 0; face < 6; ++face) {
        auto& hist = histograms[face];
        for (int bit = 1; bit <= block.full[face]; bit <<= 1) {
            for (int mask = 0; mask <= block.full[face]; ++mask) {
                if ((mask & bit) != 0) {
                    hist[mask] += hist[mask ^ bit];
                }
            }
        }
        Histograms::value_type hit(hist.size());
        for (int mask = 0; mask <= block.full[face]; ++mask) {
            hit[mask] = 1 - (hist[block.full[face] ^ mask] + penalties[face][mask]) / states.size();
        }
        hist = std::move(hit);
    }
    return histograms;
}

Laws child_laws(const Block& block, const std::vector<Mask>& states, const Histograms& hit,
                const Qualification& minimum, bool adaptive, double size_weight) {
    Laws laws;
    for (int entry = 0; entry < 6; ++entry) {
        const int full = block.full[entry];
        auto& law = laws[entry];
        law.resize(full + 1);
        std::vector<Outcomes> penalties(full + 1);
        const auto restrictions = entry_restrictions(block, entry, minimum);
        for (Mask open : states) {
            if ((open & block.faces[entry]) == 0) {
                continue;
            }
            const auto options = candidates(block, open, minimum,
                size_weight == 1 ? nullptr : &hit, entry, size_weight);
            int covered = 0;
            for (const auto& option : options) {
                const int next = covered | option.traces[entry];
                if (next != covered) {
                    Outcomes product{1};
                    int width = 1;
                    for (int face = 0; face < 6; ++face) {
                        if (face == entry) {
                            continue;
                        }
                        const double rate = hit[face ^ 1][option.traces[face]];
                        for (int outcome = 0; outcome < width; ++outcome) {
                            product[outcome + width] = product[outcome] * rate;
                            product[outcome] *= 1 - rate;
                        }
                        width *= 2;
                    }
                    for (int outcome = 0; outcome < 32; ++outcome) {
                        law[full ^ covered][outcome] += product[outcome];
                        law[full ^ next][outcome] -= product[outcome];
                    }
                    for (const auto& [footprint, far, required] : restrictions) {
                        if ((option.traces[entry] & footprint) != 0
                            && !accepts_entry(option.traces, far, required)) {
                            for (int outcome = 0; outcome < 32; ++outcome) {
                                penalties[footprint][outcome] += product[outcome];
                            }
                        }
                    }
                    covered = next;
                }
                if (!adaptive) {
                    break;
                }
            }
        }
        for (int bit = 1; bit <= full; bit <<= 1) {
            for (int mask = 0; mask <= full; ++mask) {
                if ((mask & bit) == 0) {
                    for (int outcome = 0; outcome < 32; ++outcome) {
                        law[mask][outcome] += law[mask | bit][outcome];
                    }
                }
            }
        }
        for (const auto& [footprint, far, required] : restrictions) {
            for (int outcome = 0; outcome < 32; ++outcome) {
                law[footprint][outcome] -= penalties[footprint][outcome];
            }
        }
    }
    return laws;
}

using Wide = unsigned __int128;
constexpr std::uint64_t block_scale = std::uint64_t{1} << 60;
constexpr std::uint64_t child_scale = std::uint64_t{1} << 30;
constexpr std::int64_t comparison_scale = std::int64_t{1} << 52;

Mask designated(const Block& block, Mask open, int minimum_sites, int minimum_faces) {
    Mask best = 0;
    int best_score = 0;
    while (std::popcount(open) >= minimum_sites) {
        Mask pending = open & -open;
        Mask component = 0;
        while (pending != 0) {
            const int site = std::countr_zero(pending);
            const Mask bit = Mask{1} << site;
            open ^= bit;
            component |= bit;
            pending = (pending ^ bit) | (block.neighbours[site] & open);
        }
        const int size = std::popcount(component);
        if (size < minimum_sites || size * 128 + 96 <= best_score) {
            continue;
        }
        int contacts = 0;
        int faces = 0;
        for (Mask face : block.faces) {
            const int count = std::popcount(component & face);
            contacts += count;
            faces += count != 0;
        }
        const int score = size * 128 + contacts;
        if (faces >= minimum_faces && score > best_score) {
            best = component;
            best_score = score;
        }
    }
    return best;
}

int exact(const Block& block, const Qualification& minimum) {
    const int sites = block.neighbours.size();
    if (sites > 27 || minimum.sites < 1 || minimum.faces < 0 || minimum.faces > 6
        || minimum.corner_far_faces < 0 || minimum.corner_far_faces > 3) {
        throw std::invalid_argument("invalid exact block parameters");
    }
    const Mask count = Mask{1} << sites;
    std::vector<std::uint64_t> weights(sites + 1);
    std::array<std::int64_t, 32> target;
    for (auto& weight : weights) {
        if (!(std::cin >> weight) || weight >= block_scale) {
            throw std::invalid_argument("invalid block weight");
        }
    }
    std::int64_t target_root;
    if (!(std::cin >> target_root) || target_root <= 0 || target_root >= comparison_scale) {
        throw std::invalid_argument("invalid root target");
    }
    for (auto& weight : target) {
        if (!(std::cin >> weight) || weight < 0 || weight > comparison_scale) {
            throw std::invalid_argument("invalid child target");
        }
    }

    std::vector<std::uint64_t> mass(count);
    std::uint64_t rounded_total = 0;
    for (Mask open = 0; open < count; ++open) {
        const std::uint64_t weight = weights[std::popcount(open)];
        if (weight > block_scale - rounded_total) {
            throw std::invalid_argument("block weight sum exceeds its scale");
        }
        rounded_total += weight;
        mass[designated(block, open, minimum.sites, minimum.faces)] += weight;
    }
    const std::uint64_t error = block_scale - rounded_total;

    std::array<std::vector<std::uint64_t>, 6> hit, rate, rejected;
    std::array<std::vector<EntryRestriction>, 6> restrictions;
    for (int face = 0; face < 6; ++face) {
        hit[face].resize(block.full[face] + 1);
        rate[face].resize(block.full[face] + 1);
        rejected[face].resize(block.full[face] + 1);
        restrictions[face] = entry_restrictions(block, face, minimum);
    }
    for (Mask component = 0; component < count; ++component) {
        if (mass[component] == 0) {
            continue;
        }
        Traces traces;
        for (int face = 0; face < 6; ++face) {
            traces[face] = block.trace(component, face);
        }
        for (int face = 0; face < 6; ++face) {
            hit[face][traces[face]] += mass[component];
            for (const auto& [footprint, far, required] : restrictions[face]) {
                if ((traces[face] & footprint) != 0 && !accepts_entry(traces, far, required)) {
                    rejected[face][footprint] += mass[component];
                }
            }
        }
    }
    for (int face = 0; face < 6; ++face) {
        const int full = block.full[face];
        auto& subtotals = hit[face];
        for (int bit = 1; bit <= full; bit <<= 1) {
            for (int mask = 0; mask <= full; ++mask) {
                if ((mask & bit) != 0) {
                    subtotals[mask] += subtotals[mask ^ bit];
                }
            }
        }
        for (int footprint = 0; footprint <= full; ++footprint) {
            rate[face][footprint] =
                (subtotals[full] - subtotals[full ^ footprint] - rejected[face][footprint]) >> 30;
        }
    }

    const auto upsets = all_upsets();
    std::vector<std::int64_t> margins(upsets.size());
    Minimum worst;
    double root = 1;
    bool passed = true;
    int laws = 0;
    for (int entry = 0; entry < 6; ++entry) {
        const int full = block.full[entry];
        const auto root_rate = rate[entry][full];
        root = std::min(root, double(root_rate) / child_scale);
        passed &= (root_rate << 22) >= static_cast<std::uint64_t>(target_root);

        std::vector<std::array<Wide, 32>> by_trace(full + 1);
        std::vector<std::array<Wide, 32>> rejected_outcomes(full + 1);
        for (Mask component = 1; component < count; ++component) {
            if (mass[component] == 0) {
                continue;
            }
            const int incoming = block.trace(component, entry);
            if (incoming == 0) {
                continue;
            }
            std::array<std::uint64_t, 32> product{child_scale};
            Traces traces;
            int width = 1;
            for (int face = 0; face < 6; ++face) {
                traces[face] = face == entry ? incoming : block.trace(component, face);
                if (face == entry) {
                    continue;
                }
                const auto r = rate[face ^ 1][traces[face]];
                for (int x = 0; x < width; ++x) {
                    product[x + width] = (product[x] * r) >> 30;
                    product[x] -= product[x + width];
                }
                width <<= 1;
            }
            for (int outcome = 0; outcome < 32; ++outcome) {
                by_trace[incoming][outcome] += Wide(mass[component]) * product[outcome];
            }
            for (const auto& [footprint, far, required] : restrictions[entry]) {
                if ((incoming & footprint) != 0 && !accepts_entry(traces, far, required)) {
                    for (int outcome = 0; outcome < 32; ++outcome) {
                        rejected_outcomes[footprint][outcome] += Wide(mass[component]) * product[outcome];
                    }
                }
            }
        }
        for (int bit = 1; bit <= full; bit <<= 1) {
            for (int mask = 0; mask <= full; ++mask) {
                if ((mask & bit) != 0) {
                    for (int outcome = 0; outcome < 32; ++outcome) {
                        by_trace[mask][outcome] += by_trace[mask ^ bit][outcome];
                    }
                }
            }
        }

        for (int footprint = 1; footprint <= full; ++footprint) {
            std::array<std::int64_t, 32> differences;
            const int complement = full ^ footprint;
            const auto lower_weight = hit[entry][full] - hit[entry][complement] - rejected[entry][footprint];
            const auto upper_weight = lower_weight + error;
            if (lower_weight == 0) {
                throw std::logic_error("block rounding left an untested footprint");
            }
            for (int outcome = 0; outcome < 32; ++outcome) {
                const Wide numerator = by_trace[full][outcome] - by_trace[complement][outcome]
                    - rejected_outcomes[footprint][outcome];
                const auto lower = static_cast<std::int64_t>((numerator << 22) / upper_weight);
                differences[outcome] = lower - target[outcome];
            }
            for (std::size_t i = 1; i < upsets.size(); ++i) {
                const auto& u = upsets[i];
                margins[i] = margins[u.parent] + differences[u.first_outcome];
                passed &= margins[i] >= 0;
                worst.update(double(margins[i]) / comparison_scale, entry, footprint, u.mask);
            }
            ++laws;
        }
    }
    std::cout << std::setprecision(12) << (passed ? "CERTIFIED" : "NOT CERTIFIED")
              << ", root lower bound " << root << ", worst certified up-set margin " << worst.margin
              << ", " << laws << " entry laws, " << upsets.size() - 1 << " nontrivial up-sets"
              << ", entry " << worst.entry << " footprint " << worst.footprint << " event " << worst.event
              << ", lost block mass " << error << " / " << block_scale << '\n';
    return passed ? 0 : 1;
}

int main(int argc, char** argv) {
    if (argc == 9 && std::string(argv[1]) == "exact") {
        const std::array<int, 3> shape{std::stoi(argv[2]), std::stoi(argv[3]), std::stoi(argv[4])};
        if (std::ranges::any_of(shape, [](int length) { return length < 2 || length > 3; })) {
            throw std::invalid_argument("exact block edge lengths must be 2 or 3");
        }
        return exact(Block(shape), {std::stoi(argv[5]), 1, std::stoi(argv[6]), std::stoi(argv[7]), std::stoi(argv[8]) != 0});
    }
    if (argc != 12 && argc != 14 && argc != 15 && argc != 16) {
        std::cerr << "usage: block_coupling A B C P Q SAMPLES MIN_SIZE fixed|adaptive SIZE_WEIGHT MIN_CONTACTS MIN_FACES [union|all EDGE_SITES [CORNER_MIN_FAR_FACES [EDGE_FOOTPRINTS]]]\n";
        return 2;
    }
    const std::array<int, 3> dims{std::stoi(argv[1]), std::stoi(argv[2]), std::stoi(argv[3])};
    if (std::ranges::any_of(dims, [](int d) { return d < 2 || d > 4; })) {
        throw std::invalid_argument("dimensions must be between 2 and 4");
    }
    const bool full_check = argc >= 14 && std::string(argv[12]) == "all";
    const int edge_sites = argc >= 14 ? std::stoi(argv[13]) : -1;
    if ((argc >= 14 && !full_check && std::string(argv[12]) != "union")
        || edge_sites < -1 || edge_sites > 63
        || (edge_sites >= 0 && dims != std::array{4, 4, 4})) {
        throw std::invalid_argument("invalid event family or edge-site mask");
    }
    const Block block(dims, edge_sites);
    const double p = std::stod(argv[4]);
    const double q = std::stod(argv[5]);
    const int count = std::stoi(argv[6]);
    const Qualification minimum{std::stoi(argv[7]), std::stoi(argv[10]), std::stoi(argv[11]),
        argc >= 15 ? std::stoi(argv[14]) : 0, argc == 16 && std::stoi(argv[15]) != 0};
    const std::string rule = argv[8];
    const double size_weight = std::stod(argv[9]);
    if (!(0 < p && p < 1 && 0 < q && q < 1 && count > 0 && minimum.sites > 0
          && minimum.face_contacts > 0 && minimum.face_contacts <= 4
          && minimum.faces >= 0 && minimum.faces <= 6
          && (rule == "fixed" || rule == "adaptive") && size_weight >= 0
          && (rule != "fixed" || size_weight == 1)
          && minimum.corner_far_faces >= 0 && minimum.corner_far_faces <= 3
          && (rule == "fixed" || (minimum.corner_far_faces == 0 && !minimum.edge_footprints)))) {
        throw std::invalid_argument("invalid model parameters");
    }
    const auto states = samples(block, count, p);
    const auto hit = hit_probabilities(block, states, minimum, rule == "adaptive");
    const auto laws = child_laws(block, states, hit, minimum, rule == "adaptive", size_weight);
    const auto upsets = full_check ? all_upsets() : std::vector<Upset>{};
    std::vector<double> margins(upsets.size());
    Outcomes benchmark;
    for (int outcome = 0; outcome < 32; ++outcome) {
        const int successes = std::popcount(static_cast<unsigned>(outcome));
        benchmark[outcome] = std::pow(q, successes) * std::pow(1 - q, 5 - successes);
    }
    Minimum worst;
    double root = 1;
    for (int entry = 0; entry < 6; ++entry) {
        root = std::min(root, hit[entry][block.full[entry]]);
        for (int in = 1; in <= block.full[entry]; ++in) {
            if (std::popcount(static_cast<unsigned>(in)) < minimum.face_contacts) {
                continue;
            }
            double total = 0;
            for (double value : laws[entry][in]) {
                total += value;
            }
            if (total <= 0) {
                throw std::runtime_error("entry footprint had no successes");
            }
            if (full_check) {
                Outcomes difference;
                for (int outcome = 0; outcome < 32; ++outcome) {
                    difference[outcome] = laws[entry][in][outcome] / total - benchmark[outcome];
                }
                for (std::size_t i = 1; i < upsets.size(); ++i) {
                    const auto& u = upsets[i];
                    margins[i] = margins[u.parent] + difference[u.first_outcome];
                    worst.update(margins[i], entry, in, u.mask);
                }
            } else {
                for (int faces = 1; faces < 32; ++faces) {
                    double all_fail = 0;
                    for (int outcome = 0; outcome < 32; ++outcome) {
                        if ((outcome & faces) == 0) {
                            all_fail += laws[entry][in][outcome];
                        }
                    }
                    const double allowed_failure = std::pow(1 - q, std::popcount(static_cast<unsigned>(faces)));
                    worst.update(allowed_failure - all_fail / total, entry, in, static_cast<unsigned>(faces));
                }
            }
        }
    }
    std::cout << std::setprecision(8) << "estimated root " << root
              << ", worst " << (full_check ? "up-set" : "union") << " margin " << worst.margin
              << " at entry " << worst.entry << " footprint " << worst.footprint
              << " event " << worst.event << '\n';
}
