// Integer replay of the four-sided hard-square transfer.
// All bit shifts of signed values use the C++20 round-down convention.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <tuple>
#include <vector>

using I = std::int64_t;
using W = __int128;
using Mask = std::uint32_t;
using std::array;
using std::vector;

[[noreturn]] void reject(const char* reason) {
    std::cerr << reason << '\n';
    std::exit(1);
}

constexpr int L = 18;
constexpr I limit = I{1} << 53;
int p, step; // lambda = (p + step*t)/128
int lower, upper, divisor; // t in [lower/divisor,upper/divisor]
I scale;

// Both polynomials have a common binary exponent. Before scaling by
// 2^exponent, err bounds the l1 norm of the error in EACH polynomial,
// and bound bounds both (stored l1 norm + err). Bound is at most 2^53.
struct Box {
    I z[L], a[L];
    int exponent;
    I err, bound;
};

I ceil_shift(I x, int s) {
    return -((-x) >> s);
}

I align_error(I x, int s, int units) {
    return s ? ceil_shift(x, s) + units : x;
}

// Either x+y, or x+lambda*y. Terms for degrees >= L go into err.
// The bounds below also certify the width of every intermediate. Before
// the last shift we need at most (128+384+step)*(2^53+2L), below 2^63.
template<bool weighted>
inline void combine(Box& out, const Box& x, const Box& y) {
    if (y.bound == 0) { out = x; return; }
    if (!weighted && x.bound == 0) { out = y; return; }
    const I u = weighted ? 128 : 1, v = weighted ? p : 1, w = weighted ? step : 0;
    const int base = x.bound ? std::max(x.exponent, y.exponent) : y.exponent;
    // Above 60 bits every shifted coefficient would still round to 0 or -1.
    const int i = x.bound ? std::min(60, base-x.exponent) : 0;
    const int j = std::min(60, base-y.exponent);
    const I tail = w*std::max(std::abs(y.z[L-1] >> j), std::abs(y.a[L-1] >> j));
    const I err = u*align_error(x.err,i,L) + (v+w)*align_error(y.err,j,L) + tail;
    const I bound = u*align_error(x.bound,i,2*L) +
                    (v+w)*align_error(y.bound,j,2*L) + tail;
    const int r = std::max(0, int(std::bit_width(std::uint64_t(bound)))-52);
    out.exponent = base + r - (weighted ? 7 : 0);
    out.err = align_error(err,r,L);
    out.bound = align_error(bound,r,2*L);
    out.z[0] = (u*(x.z[0] >> i) + v*(y.z[0] >> j)) >> r;
    out.a[0] = (u*(x.a[0] >> i) + v*(y.a[0] >> j)) >> r;
    for (int k = 1; k < L; ++k) {
        out.z[k] = (u*(x.z[k] >> i) + v*(y.z[k] >> j) + w*(y.z[k-1] >> j)) >> r;
        out.a[k] = (u*(x.a[k] >> i) + v*(y.a[k] >> j) + w*(y.a[k-1] >> j)) >> r;
    }
}

struct Face {
    int k, mask, n;
    vector<int> words, index;
    explicit Face(int width) : k(width), mask((1 << k)-1), index(1 << k, -1) {
        // A noncorner blocked site lies in a blocked pair. At the two
        // ends of a face we permit the other site to be across a seam.
        for (int w = 0; w <= mask; ++w) {
            int isolated = w & ~((w << 1) | (w >> 1));
            if (!(isolated & (mask-1) & (mask >> 1))) {
                index[w] = int(words.size());
                words.push_back(w);
            }
        }
        n = int(words.size());
    }

    int count() const { return n*n*n*n; }

    Mask bits(int i) const {
        Mask d = 0;
        for (int r = 0; r < 4; ++r, i /= n)
            d |= Mask(words[i % n]) << (r*k);
        return d;
    }

    int number(Mask d) const {
        int i = 0;
        for (int r = 3; r >= 0; --r) {
            int j = index[(d >> (r*k)) & mask];
            if (j < 0) reject("unrepresented blocked face");
            i = i*n+j;
        }
        return i;
    }
};

// A small arithmetic circuit for one side of the diamond. Incoming and
// outgoing carries are the occupancies immediately before the corners.
// Node zero is identically zero. All other leaves refer to the input tensor.
struct Gate { int x,y; bool weighted; };

struct Circuit {
    vector<Gate> ops;
    vector<int> output;
    vector<Box> mem;
    int leaves;

    Circuit(const Face& old, const Face& now) : leaves(2*old.n) {
        const int hi = 1 << (now.k-1);
        std::map<std::tuple<int,int,bool>,int> cache;
        auto gate = [&](int x, int y, bool weighted) {
            auto [it, fresh] = cache.emplace(std::tuple{x,y,weighted},leaves+1+int(ops.size()));
            if (fresh) ops.push_back({x,y,weighted});
            return it->second;
        };

        // w is an occupied subset of the new side. A bit in position i
        // blocks i-1 when i>0 and also i, across the seam for i=k-1.
        vector<int> a(2*hi);
        for (int w = 0; w < 2*hi; ++w) {
            int d = (w | (w >> 1)) & (hi-1);
            int i = old.index[d], j = old.index[d | 1];
            if (i < 0 || j < 0) reject("bad child index");
            a[w] = gate(1+2*i, 1+2*j+1, false);
        }
        // Replace the low bits one at a time by blocked bits. A one
        // permits only the vacant term. A zero permits both terms.
        for (int bit = 1; bit < hi; bit *= 2) {
            for (int w = 0; w < 2*hi; ++w) if (!(w & bit)) {
                int vacant = a[w], occupied = a[w | bit];
                a[w] = gate(vacant, occupied, true);
                a[w | bit] = vacant;
            }
        }
        for (int d : now.words) {
            output.push_back(a[d & (hi-1)]);
            output.push_back((d & hi) ? 0 : gate(0, a[d | hi], true));
        }
        mem.resize(1+leaves+ops.size());
    }

    void evaluate() {
        int next = 1+leaves;
        for (auto [x,y,weighted] : ops) {
            if (weighted) combine<true>(mem[next],mem[x],mem[y]);
            else combine<false>(mem[next],mem[x],mem[y]);
            ++next;
        }
    }

    void first(const Box* in, int carry) {
        for (int j = 0; j < leaves/2; ++j) {
            mem[1+2*j+carry] = in[j];
            mem[1+2*j+1-carry] = Box{};
        }
        evaluate();
    }

    void apply(const Box* in) {
        std::copy_n(in,leaves,mem.begin()+1);
        evaluate();
    }

    const Box& get(int side, int carry) const { return mem[output[2*side+carry]]; }
};

struct Orbits {
    Face f{7};
    vector<int> reps;
    vector<int> id;
    static constexpr Mask all = (1u << 28)-1;

    static Mask canonical(Mask d) {
        Mask r = d & 1;
        for (int i = 1; i < 28; ++i) r |= ((d >> i) & 1) << (28-i);
        Mask z = std::min(d,r);
        for (int j = 7; j < 28; j += 7) {
            z = std::min(z, ((d >> j) | (d << (28-j))) & all);
            z = std::min(z, ((r >> j) | (r << (28-j))) & all);
        }
        return z;
    }

    Orbits() : id(f.count(),-1) {
        for (int i = 0; i < f.count(); ++i) {
            Mask d = f.bits(i);
            Mask adjacent = (d << 1) | (d >> 1) | (d << 27) | (d >> 27);
            Mask corners = all/127;
            if (d & ~(adjacent | corners)) continue;
            int first = f.number(canonical(d));
            if (first == i) {
                id[i] = int(reps.size());
                reps.push_back(i);
            } else {
                if (first > i || id[first] < 0) reject("bad dihedral quotient");
                id[i] = id[first];
            }
        }
        if (reps.size() != 1429516) reject("wrong orbit count");
    }

    int lookup(Mask d) const {
        int j = id[f.number(d)];
        if (j < 0) reject("unrepresented exterior mask");
        return j;
    }
};

struct Output { int third, fourth, pos; };

vector<Box> transfer(int k, const vector<Box>& src, const vector<int>* reps) {
    Face old(k-1), now(k);
    Circuit op(old,now);
    int a = old.n, b = now.n;
    if (int(src.size()) != old.count()) reject("bad tensor size");
    const int size = reps ? int(reps->size()) : now.count();
    vector<Box> out(size);
    vector<vector<Output>> targets(b*b);
    for (int i = 0; i < size; ++i) {
        int j = reps ? (*reps)[i] : i;
        targets[j % (b*b)].push_back({(j/(b*b))%b, j/(b*b*b), i});
    }
    for (auto& group : targets)
        std::sort(group.begin(),group.end(),[](Output u, Output v){ return u.third < v.third; });

    // The first face receives the bit leaving the fourth. Sum over the
    // two choices of that bit only after carrying it around the diamond.
    vector<Box> first(2*b*a*a*a), second(2*b*a*a), third(2*b*a);
    for (int q : {0,1}) {
        for (int i = 0; i < a*a*a; ++i) {
            op.first(src.data()+i*a,q);
            for (int u = 0; u < b; ++u)
                for (int c : {0,1}) first[2*(i+u*a*a*a)+c] = op.get(u,c);
        }
        for (int u = 0; u < b; ++u) {
            for (int i = 0; i < a*a; ++i) {
                op.apply(first.data()+2*a*(i+u*a*a));
                for (int v = 0; v < b; ++v)
                    for (int c : {0,1}) second[2*(i+v*a*a)+c] = op.get(v,c);
            }
            for (int v = 0; v < b; ++v) {
                auto& group = targets[u+b*v];
                if (group.empty()) continue;
                for (int i = 0; i < a; ++i) {
                    op.apply(second.data()+2*a*(i+v*a));
                    for (int w = 0; w < b; ++w)
                        for (int c : {0,1}) third[2*(i+w*a)+c] = op.get(w,c);
                }
                int previous = -1;
                for (auto [w,x,j] : group) {
                    if (w != previous) {
                        op.apply(third.data()+2*a*w);
                        previous = w;
                    }
                    if (q == 0) out[j] = op.get(x,q);
                    else {
                        Box total;
                        combine<false>(total,out[j],op.get(x,q));
                        out[j] = total;
                    }
                }
            }
        }
    }
    std::cerr << "Integrated shell " << k << ", " << size << " boundary classes\n";
    return out;
}

struct Exterior {
    I value;
    array<Mask,8> masks;
};

// Add the exterior part of the test after the conditional expectation.
// The unscaled test in the replay is scale * a/z.
void finish(Box& x, Mask d, const vector<Exterior>& exterior) {
    I b = 0;
    for (const auto& event : exterior)
        for (Mask m : event.masks) if (!(d & m)) b += event.value;
    for (int k = 0; k < L; ++k)
        x.a[k] += I((W(b)*x.z[k])/scale);
    x.err = 2*x.err+L;
    x.bound = 2*x.bound+2*L;
    if (x.z[0] <= x.err) reject("denominator enclosure too wide");
}

W floor_div(W x, int d) { return x/d - (x%d < 0); }

// Lower bound the cross product on the whole activity band by Horner
// interval evaluation. Integers below are in units of 2^(e_x+e_y).
bool positive(const Box& x, const Box& y) {
    W c[2*L-1]{};
    for (int i = 0; i < L; ++i)
        for (int j = 0; j < L; ++j)
            c[i+j] += W(x.a[i])*y.z[j] - W(y.a[i])*x.z[j];
    W loss = 2*(W(x.err)*y.bound + W(y.err)*x.bound);
    W lo = 0;
    for (int i = 2*L-2; i >= 0; --i) {
        lo = c[i] + floor_div(lo*(lo >= 0 ? lower : upper),divisor);
    }
    return lo > loss;
}

void check_edges(const Orbits& ring, const vector<Box>& values) {
    long long edges = 0;
    for (int i = 0; i < int(ring.reps.size()); ++i) {
        Mask d = ring.f.bits(ring.reps[i]);
        array<int,32> next;
        int n = 0;
        for (int j = 0; j < 28; ++j) {
            Mask bit = Mask(1) << j;
            Mask pair = bit | (Mask(1) << ((j+1)%28));
            if (j%7 == 0 && !(d & bit)) next[n++] = ring.lookup(d | bit);
            if ((d & pair) != pair) next[n++] = ring.lookup(d | pair);
        }
        std::sort(next.begin(),next.begin()+n);
        for (int t = 0; t < n; ++t) if (t == 0 || next[t] != next[t-1]) {
            int j = next[t];
            if (!positive(values[i],values[j])) {
                std::cerr << "Failed comparison " << d << " to " << ring.f.bits(ring.reps[j]) << '\n';
                reject("strict monotonicity not certified");
            }
            ++edges;
        }
    }
    if (edges != 21887887) reject("wrong edge count");
    std::cout << "Verified " << edges << " strict comparisons on the entire band.\n";
}

int main() {
    int lo,hi,s,count;
    if (!(std::cin >> lo >> hi >> s >> count) ||
        lo < 275 || hi <= lo || hi > 300 || s < 0 || s > 60 || count < 0 || count > 10000)
        reject("bad band header");
    scale = I{1} << s;
    p = lo*128/100;
    step = (hi*128+99)/100-p;
    lower = 128*lo-100*p;
    upper = 128*hi-100*p;
    divisor = 100*step;
    if (lower < 0 || lower >= upper || upper > divisor || step > 32 || p+step > 384)
        reject("bad parameter interval");

    vector<Exterior> outer(count);
    I left = scale;
    for (auto& f : outer) {
        if (!(std::cin >> f.value) || f.value < -(left/8) || f.value > left/8)
            reject("large exterior term");
        left -= 8*std::abs(f.value);
        for (Mask& m : f.masks)
            if (!(std::cin >> m) || !m || m > Orbits::all) reject("bad exterior event");
    }
    vector<Box> input(4096);
    for (Box& x : input) {
        if (!(std::cin >> x.exponent >> x.err) ||
            x.exponent < 0 || x.exponent > 4096 || x.err < 0 || x.err > limit)
            reject("bad initial enclosure");
        I a = 0, z = 0;
        for (I& v : x.z) {
            if (!(std::cin >> v) || v < 0 || v > limit) reject("bad partition coefficient");
            z += v;
        }
        for (I& v : x.a) {
            if (!(std::cin >> v) || v < -limit || v > limit) reject("bad observation coefficient");
            a += std::abs(v);
        }
        x.bound = std::max(a,z)+x.err;
        if (x.bound > limit || x.z[0] <= x.err) reject("invalid initial bound");
    }

    Face inner(3);
    vector<Box> values(inner.count());
    for (int i = 0; i < inner.count(); ++i) values[i] = input[inner.bits(i)];
    for (int k = 4; k <= 6; ++k)
        values = transfer(k,values,nullptr);
    Orbits ring;
    values = transfer(7,values,&ring.reps);
    for (int i = 0; i < int(values.size()); ++i)
        finish(values[i],ring.f.bits(ring.reps[i]),outer);
    check_edges(ring,values);
}
