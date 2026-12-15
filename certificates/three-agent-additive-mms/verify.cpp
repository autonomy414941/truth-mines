// Standalone zero-dependency C++20 exact integer proof-tree verifier for 3-Agent Additive Goods MMS >= num/den.
// Reads uncompressed TM3MMS01 binary stream from a file path (or "-" for stdin) and verifies:
//   1. Header magic "TM3MMS01" and target rational alpha = num / den (0 < num <= den).
//   2. Canonical 116-row root constraint system for IsSymHardTensor27Goods(num / den).
//   3. Every SplitCnC node: i1 < 3, slice_k < 3, mask != 0, mask <= slice_mask(i1, slice_k), recursively L then H.
//   4. Every SplitPart node: (q0, q1, q2) pairwise disjoint and covering all 27 atoms, recursively 0, 1, 2.
//   5. Every Leaf node: exact 128-bit integer arithmetic check of Motzkin's transposition theorem:
//        - count >= 1, strictly increasing valid row indices, all multipliers >= 1
//        - for all 81 variables w_k >= 0: sum_t mult_t * A[row_t, k] >= 0
//        - at least one active row is strict (<)
//        - sum_t mult_t * rhs_num[row_t] <= 0  (giving 0 <= LHS < RHS <= 0, contradiction!)
//   6. Exact EOF with zero trailing bytes.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

static constexpr int N_VARS = 81;

struct ExactRow {
    std::vector<std::pair<int, int>> nz; // (var 0..80, coeff in {-1, +1})
    int64_t rhs_num;
    bool is_strict;
};

static int atom_coord(int idx, int agent) {
    if (agent == 0) return idx / 9;
    if (agent == 1) return (idx / 3) % 3;
    return idx % 3;
}

static uint32_t slice_mask(int agent, int s) {
    uint32_t m = 0;
    for (int a = 0; a < 27; ++a) {
        if (atom_coord(a, agent) == s) m |= (1u << a);
    }
    return m;
}

static std::vector<ExactRow> build_root_rows(int64_t num, int64_t den) {
    std::vector<ExactRow> rows;
    rows.reserve(256);
    // 1. Rows 0..80: Singletons w_{i,a} < num / den
    for (int k = 0; k < 81; ++k) {
        rows.push_back(ExactRow{{{k, +1}}, num, true});
    }
    // 2. Rows 81..98: Unit-slice equalities sum_{coord(a,i)=s} w_{i,a} == 1 (<= den/den and -sum <= -den/den)
    for (int i = 0; i < 3; ++i) {
        for (int s = 0; s < 3; ++s) {
            std::vector<std::pair<int, int>> pos, neg;
            for (int a = 0; a < 27; ++a) {
                if (atom_coord(a, i) == s) {
                    pos.push_back({27 * i + a, +1});
                    neg.push_back({27 * i + a, -1});
                }
            }
            rows.push_back(ExactRow{std::move(pos), den, false});
            rows.push_back(ExactRow{std::move(neg), -den, false});
        }
    }
    // 3. Rows 99..110: Ordered-slice bounds for d in 0..2, j != d, s in {1, 2}
    for (int d = 0; d < 3; ++d) {
        for (int j = 0; j < 3; ++j) {
            if (d == j) continue;
            for (int s : {1, 2}) {
                std::vector<std::pair<int, int>> nz;
                for (int a = 0; a < 27; ++a) {
                    if (atom_coord(a, d) == s) nz.push_back({27 * j + a, +1});
                }
                rows.push_back(ExactRow{std::move(nz), num, true});
            }
        }
    }
    // 4. Rows 111..115: 48-fold symmetry breaking
    rows.push_back(ExactRow{{{27, +1}, {0, -1}}, 0, false});
    rows.push_back(ExactRow{{{54, +1}, {27, -1}}, 0, false});
    const int pairs[3][2] = {{0, 1}, {1, 2}, {2, 0}};
    for (auto [d, j] : pairs) {
        std::vector<std::pair<int, int>> nz;
        for (int a = 0; a < 27; ++a) {
            if (atom_coord(a, d) == 2) nz.push_back({27 * j + a, +1});
            else if (atom_coord(a, d) == 1) nz.push_back({27 * j + a, -1});
        }
        rows.push_back(ExactRow{std::move(nz), 0, false});
    }
    return rows;
}

static ExactRow make_mask_row(int agent, uint32_t mask, int sign, int64_t rhs_num) {
    std::vector<std::pair<int, int>> nz;
    nz.reserve(27);
    uint32_t m = mask;
    while (m) {
        int a = __builtin_ctz(m);
        m &= (m - 1);
        nz.push_back({27 * agent + a, sign});
    }
    return ExactRow{std::move(nz), rhs_num, true};
}

struct ByteReader {
    std::vector<uint8_t> data;
    size_t pos = 0;

    bool read_bytes(void* dst, size_t n) {
        if (pos + n > data.size()) return false;
        std::memcpy(dst, data.data() + pos, n);
        pos += n;
        return true;
    }
    bool read_u8(uint8_t& out) {
        if (pos >= data.size()) return false;
        out = data[pos++];
        return true;
    }
    bool read_u32(uint32_t& out) {
        uint8_t b[4];
        if (!read_bytes(b, 4)) return false;
        out = (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
        return true;
    }
    bool read_uvarint(uint64_t& out) {
        out = 0;
        int shift = 0;
        while (true) {
            if (pos >= data.size() || shift >= 64) return false;
            uint8_t byte = data[pos++];
            out |= (uint64_t)(byte & 0x7Fu) << shift;
            if ((byte & 0x80u) == 0) return true;
            shift += 7;
        }
    }
};

struct VerifyStats {
    uint64_t leaves = 0;
    uint64_t cnc_nodes = 0;
    uint64_t part_nodes = 0;
    uint64_t total_terms = 0;
    uint64_t max_mult = 0;
    int max_depth = 0;
};

static void fail(const std::string& msg) {
    std::fprintf(stderr, "VERIFY FAIL: %s\n", msg.c_str());
    std::exit(1);
}

static void verify_node(
    ByteReader& rd,
    std::vector<ExactRow>& rows,
    int64_t num,
    int64_t den,
    int64_t hi_num,
    int depth,
    VerifyStats& st
) {
    if (depth > 500) fail("recursion depth exceeded 500");
    if (depth > st.max_depth) st.max_depth = depth;

    uint8_t tag = 0;
    if (!rd.read_u8(tag)) fail("unexpected EOF reading node tag");

    if (tag == 0x00) {
        // Leaf: exact Motzkin dual certificate
        uint64_t count = 0;
        if (!rd.read_uvarint(count) || count == 0 || count > rows.size()) {
            fail("invalid leaf term count");
        }
        std::array<__int128, N_VARS> col_sum{};
        col_sum.fill(0);
        __int128 rhs_sum = 0;
        bool has_strict = false;
        int64_t prev_idx = -1;

        for (uint64_t t = 0; t < count; ++t) {
            uint64_t r_idx = 0, mult = 0;
            if (!rd.read_uvarint(r_idx) || !rd.read_uvarint(mult)) {
                fail("unexpected EOF reading leaf term");
            }
            if (r_idx >= rows.size() || (int64_t)r_idx <= prev_idx) {
                fail("out-of-range or unsorted row_idx in leaf");
            }
            if (mult == 0 || mult > (1ULL << 62)) {
                fail("zero or overflowing multiplier in leaf");
            }
            prev_idx = (int64_t)r_idx;
            if (mult > st.max_mult) st.max_mult = mult;

            const ExactRow& row = rows[r_idx];
            if (row.is_strict) has_strict = true;
            __int128 u = (__int128)mult;
            rhs_sum += u * (__int128)row.rhs_num;
            for (auto [var_k, coeff] : row.nz) {
                col_sum[var_k] += u * (__int128)coeff;
            }
        }
        if (!has_strict) fail("leaf certificate has no strict (<) inequality active");
        if (rhs_sum > 0) fail("leaf certificate scaled RHS sum is strictly positive");
        for (int k = 0; k < N_VARS; ++k) {
            if (col_sum[k] < 0) {
                fail("leaf certificate dual sum < 0 on variable " + std::to_string(k));
            }
        }
        ++st.leaves;
        st.total_terms += count;
    } else if (tag == 0x01) {
        // SplitCnC: Paired Cut-and-Choose dichotomy
        uint8_t i1 = 0, sk = 0;
        uint32_t mask = 0;
        if (!rd.read_u8(i1) || !rd.read_u8(sk) || !rd.read_u32(mask)) {
            fail("unexpected EOF reading SplitCnC");
        }
        if (i1 >= 3 || sk >= 3) fail("invalid cutter or slice in SplitCnC");
        uint32_t sm = slice_mask(i1, sk);
        if (mask == 0 || (mask & ~sm) != 0) {
            fail("SplitCnC mask is empty or not contained in cutter slice");
        }
        int j1 = (i1 == 0) ? 1 : 0;
        int j2 = 3 - (int)i1 - j1;
        size_t base_sz = rows.size();

        // Child L: w_{j1}(S) < alpha and w_{j2}(S) < alpha
        rows.push_back(make_mask_row(j1, mask, +1, num));
        rows.push_back(make_mask_row(j2, mask, +1, num));
        verify_node(rd, rows, num, den, hi_num, depth + 1, st);
        rows.resize(base_sz);

        // Child H: -w_{j1}(S) < -(3 - 2*alpha) and -w_{j2}(S) < -(3 - 2*alpha)
        rows.push_back(make_mask_row(j1, mask, -1, -hi_num));
        rows.push_back(make_mask_row(j2, mask, -1, -hi_num));
        verify_node(rd, rows, num, den, hi_num, depth + 1, st);
        rows.resize(base_sz);

        ++st.cnc_nodes;
    } else if (tag == 0x02) {
        // SplitPart: 3-partition disjunction
        uint32_t q[3] = {0, 0, 0};
        if (!rd.read_u32(q[0]) || !rd.read_u32(q[1]) || !rd.read_u32(q[2])) {
            fail("unexpected EOF reading SplitPart");
        }
        constexpr uint32_t ALL27 = (1u << 27) - 1u;
        if ((q[0] & q[1]) != 0 || (q[0] & q[2]) != 0 || (q[1] & q[2]) != 0 ||
            (q[0] | q[1] | q[2]) != ALL27) {
            fail("SplitPart masks do not form a disjoint 3-partition of Atom27");
        }
        size_t base_sz = rows.size();
        for (int i = 0; i < 3; ++i) {
            rows.push_back(make_mask_row(i, q[i], +1, num));
            verify_node(rd, rows, num, den, hi_num, depth + 1, st);
            rows.resize(base_sz);
        }
        ++st.part_nodes;
    } else {
        fail("unknown node tag " + std::to_string((int)tag));
    }
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 4) {
        std::fprintf(stderr, "Usage: %s <proof.bin | -> [expect_num expect_den]\n", argv[0]);
        return 2;
    }
    ByteReader rd;
    std::string path = argv[1];
    if (path == "-") {
        std::ios::sync_with_stdio(false);
        char buf[65536];
        while (std::cin.read(buf, sizeof(buf)) || std::cin.gcount() > 0) {
            rd.data.insert(rd.data.end(), (uint8_t*)buf, (uint8_t*)buf + std::cin.gcount());
        }
    } else {
        std::ifstream f(path, std::ios::binary);
        if (!f) fail("cannot open certificate file: " + path);
        f.seekg(0, std::ios::end);
        size_t sz = (size_t)f.tellg();
        f.seekg(0, std::ios::beg);
        rd.data.resize(sz);
        if (sz > 0) f.read((char*)rd.data.data(), sz);
    }

    char magic[8];
    if (!rd.read_bytes(magic, 8) || std::memcmp(magic, "TM3MMS01", 8) != 0) {
        fail("bad magic header (expected TM3MMS01)");
    }
    uint32_t u_num = 0, u_den = 0;
    if (!rd.read_u32(u_num) || !rd.read_u32(u_den)) {
        fail("truncated header");
    }
    if (u_num == 0 || u_den == 0 || u_num > u_den) {
        fail("invalid rational num/den in header (must satisfy 0 < num <= den)");
    }
    if (argc == 4) {
        uint32_t exp_num = (uint32_t)std::stoul(argv[2]);
        uint32_t exp_den = (uint32_t)std::stoul(argv[3]);
        if (u_num != exp_num || u_den != exp_den) {
            fail("certificate rational " + std::to_string(u_num) + "/" + std::to_string(u_den) +
                 " does not match expected " + std::to_string(exp_num) + "/" + std::to_string(exp_den));
        }
    }

    int64_t num = (int64_t)u_num;
    int64_t den = (int64_t)u_den;
    int64_t hi_num = 3 * den - 2 * num;

    std::vector<ExactRow> rows = build_root_rows(num, den);
    VerifyStats st;
    verify_node(rd, rows, num, den, hi_num, 0, st);

    if (rd.pos != rd.data.size()) {
        fail("trailing unparsed bytes after root proof tree");
    }

    std::printf(
        "CERTIFIED: ThreeAgentAdditiveGoodsMMS >= %lld/%lld | leaves=%llu cnc_splits=%llu part_splits=%llu terms=%llu max_mult=%llu max_depth=%d\n",
        (long long)num, (long long)den,
        (unsigned long long)st.leaves,
        (unsigned long long)st.cnc_nodes,
        (unsigned long long)st.part_nodes,
        (unsigned long long)st.total_terms,
        (unsigned long long)st.max_mult,
        st.max_depth
    );
    return 0;
}
