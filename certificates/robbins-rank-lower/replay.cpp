// Lower bound for Robbins' limiting expected rank.
// All expectation and quadrature bounds are evaluated in integer arithmetic.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using i64 = std::int64_t;
using Wide = __int128_t;
using Vec = std::vector<i64>;

constexpr i64 S = 1'000'000'000'000;  // unit for heights, rates, bounds
constexpr i64 B = 3 * S / 2;
constexpr i64 P = i64(1) << 48;       // unit for probability lower bounds
constexpr i64 M = i64(1) << 60;       // working mantissa

static void require(bool test, const char* message) {
    if (!test) throw std::runtime_error(message);
}

static i64 small(Wide x) {
    require(x >= std::numeric_limits<i64>::min() && x <= std::numeric_limits<i64>::max(),
            "integer out of bounds");
    return static_cast<i64>(x);
}

static i64 down(Wide x, i64 y) {
    require(y > 0, "nonpositive denominator");
    return small(x >= 0 ? x / y : -1 - ((-1 - x) / y));
}

static i64 up(Wide x, i64 y) {
    return -down(-x, y);
}

static i64 root(Wide n) {
    require(0 <= n && n < (Wide(1) << 100), "square root range");
    i64 a = 0;
    for (i64 h = i64(1) << 49; h; h /= 2)
        if (Wide(a+h)*(a+h) <= n) a += h;
    return a;
}

// Upper bound on S exp(-x/S) via (1 + t/n)^(-n).
static i64 upper_exp(i64 x) {
    require(x >= 0, "negative exponential argument");
    constexpr i64 n = 1 << 20;
    i64 p = up(Wide(n)*S*S, n*S + x);
    for (i64 j = 1; j < n; j *= 2) p = up(Wide(p)*p, S);
    return p;
}

// Lower bound m / (M 2^e) on exp(-x/S). A degree-15 alternating
// expansion on [0,1/4] followed by squaring and exact normalization.
static std::pair<i64,int> lower_exp(i64 x) {
    require(0 <= x && x < 20000*S, "total Poisson rate range");
    i64 scale = S;
    while (4*x > scale) scale *= 2;
    i64 m = M;
    for (int k = 15; k > 0; --k) {
        Wide z = Wide(x)*m;
        m = M - (k%2 ? up(z, k*scale) : down(z, k*scale));
    }
    int e = 0;
    while (scale != S) {
        scale /= 2;
        m = down(Wide(m)*m, M);
        e *= 2;
        if (m < M/2) { m *= 2; ++e; }
    }
    return {m,e};
}

// P(w) is the score tail for the reference policy, I(w) its integral
// from w to infinity. These two functions round down in units of S.
static i64 score(i64 w) {
    require(w >= 0, "negative height");
    if (w <= 2*S) return S - up(w, 3);
    return small((Wide(4)*S*S*S)/(Wide(3)*w*w));
}

static i64 tail(i64 w) {
    if (w <= 2*S) return 2*S - w + down(Wide(w)*w, 6*S);
    return down(Wide(4)*S*S, 3*w);
}

struct Grid {
    int J;
    Vec inverse;

    explicit Grid(int j) : J(j), inverse(j+1) {
        for (int k = 1; k <= J; ++k)
            inverse[k] = 3*k >= J ? 3*S*(J-k)/J : root(Wide(4)*J*S*S/(3*k));
    }

    // Integral above w of (P(t)-k/J)_+, in units of S, error <= 2.
    i64 call(i64 w, int k) const {
        if (k == 0) return tail(w);
        i64 m = inverse[k];
        if (w >= m) return 0;
        return tail(w) - tail(m) - k*(m-w)/J;
    }

    // The jump is P(t)-1_{t<x} on t >= low. We first round the jump
    // randomly to the two neighboring lattice points with unchanged mean.
    // Second differences of calls give the integrated rounding weights.
    std::pair<Vec,Vec> rates(i64 x, i64 low, i64 rho, int sign) const {
        i64 z = std::max(low,x);
        Vec pos(J+2), neg(J+2);
        for (int k = 0; k <= J; ++k) {
            pos[k] = call(z,k);
            neg[k] = (J-k)*(z-low)/J - tail(low) + tail(z)
                     + call(low,J-k) - call(z,J-k);
        }
        if (sign < 0) std::swap(pos,neg);
        auto diff = [](const Vec& v, int k) { return v[k-1]-2*v[k]+v[k+1]; };
        Vec plus(J+1), minus(J+1);
        for (int k = 1; k <= J; ++k) {
            // Call errors <= 8, second difference errors <= 32.
            plus[k] = up(Wide(J)*rho*(diff(pos,k)+32), S);
            minus[k] = std::max<i64>(0, down(Wide(J)*rho*(diff(neg,k)-32), S));
            require(plus[k] >= 0, "invalid jump intensity");
        }
        return {plus,minus};
    }
};

// A subdistribution of a nonnegative compound Poisson law on the integers.
// The missing probability goes to zero. A missing first moment is charged
// separately when this law enters with the positive sign.
struct Law {
    Vec p;
    i64 missing;  // upper bound in units of S on the missing lattice mean

    explicit Law(const Vec& rates) {
        const int J = int(rates.size())-1;
        i64 total = 0, mean = 0, variance = 0;
        for (int k = 1; k <= J; ++k) {
            total += rates[k];
            mean += k*rates[k];
            variance += k*k*rates[k];
        }
        require(mean < 200000*S && variance >= 0, "compound mean or variance");
        auto [m,e] = lower_exp(total);
        Vec last(2*J), scaled(J+1);
        for (int k = 1; k <= J; ++k) scaled[k] = k*rates[k];
        last[0] = last[J] = m;
        Wide moment = 0;
        i64 sum = 0;
        const int limit = int(mean/S + 10*root(variance/S+1) + 8*J);
        for (int j = 0; j <= limit; ++j) {
            if (j) {
                // j p_j = sum_k k lambda_k p_{j-k}. All entries in last
                // have common exponent e. Underflow only loses lower mass.
                Wide a = 0;
                int at = j%J;
                for (int k = 1; k <= std::min(j,J); ++k)
                    a += Wide(scaled[k])*last[J+at-k];
                a /= j*S;
                while (a > M) {
                    require(e > 0, "failed normalization");
                    --e;
                    a /= 2;
                    for (auto& t : last) t /= 2;
                }
                last[at] = last[J+at] = m = small(a);
            }
            i64 q = e >= 48 ? 0 : (m >> (12+e));
            p.push_back(q);
            sum += q;
            moment += Wide(j)*q;
        }
        require(sum <= P && moment*S <= Wide(mean)*P, "subdistribution bound");
        p[0] += P-sum;
        missing = mean - down(moment*S,P);
    }
};

// Given X and Y independent, tabulate E[(h+X-Y)_+]/J at integer h,
// using cumulative probabilities and first moments of Y. Between integers
// this expectation is linear.
struct Hinge {
    int J;
    Law pos, neg;
    Vec below, first;
    std::vector<std::pair<int,i64>> support;
    std::vector<std::pair<int,i64>> cache;

    Hinge(int j, const std::pair<Vec,Vec>& pair)
        : J(j), pos(pair.first), neg(pair.second) {
        below.push_back(0);
        first.push_back(0);
        for (int i = 0; i < int(neg.p.size()); ++i) {
            below.push_back(below.back()+neg.p[i]);
            first.push_back(small(Wide(first.back()) + Wide(i)*neg.p[i]));
        }
        for (int i = 0; i < int(pos.p.size()); ++i)
            if (pos.p[i]) support.emplace_back(i,pos.p[i]);
    }

    i64 lattice(int h) {
        for (auto [k,c] : cache) if (k == h) return c;
        Wide s = 0;
        for (auto [i,p] : support) {
            int m = i+h;
            if (m <= 0) continue;
            int k = std::min(m,int(neg.p.size()));
            s += Wide(p)*(Wide(m)*below[k]-first[k]);
        }
        require(s >= 0, "negative hinge");
        i64 ans = up(((s+P-1)/P)*S, P*J) + up(pos.missing,J);
        cache.emplace_back(h,ans);
        return ans;
    }

    i64 at(i64 offset) {
        i64 h = down(Wide(offset)*J,S);
        require(-500000 < h && h < 500000, "lattice offset range");
        i64 t = small(Wide(offset)*J - Wide(h)*S);
        i64 a = lattice(int(h)), b = lattice(int(h)+1);
        return a + up(Wide(t)*(b-a), S);
    }
};

// C(v) = v*(a*v+z)/K. The triangle has height v*d and base d
// on each side of the reference threshold. The last span continues forever.
constexpr i64 K = 384000;
struct Span { int end; i64 a,z,d; };
constexpr std::array<Span,10> spans{{
    {2,3600,0,0},
    {3,2400,2400,11180},
    {4,1344,5568,17029},
    {6,288,9792,22583},
    {8,0,11520,24494},
    {12,-200,13120,26140},
    {16,-160,12640,25658},
    {24,-60,11040,23979},
    {32,0,9600,22360},
    {256,0,9600,22360}
}};

static void check_spans() {
    int start = 1;
    i64 prev = K*3/320;
    for (Span s : spans) {
        require(s.end > start && s.a*start + s.z == prev, "discontinuity");
        require(K*s.d*s.d <= 2*s.z*100000*100000, "triangle over budget");
        require(0 <= s.d && s.d < 30000 && s.z >= 0, "triangle shape");
        prev = s.a*s.end+s.z;
        require(prev >= 0, "negative allowance");
        start = s.end;
    }
    require(spans.back().a == 0 && prev*40 == K && spans.back().d >= 22000,
            "terminal allowance");
}

// The mean signed sum before multiplication by the Poisson intensity.
// As a function of theta, this has its maximum at theta = x, or
// at the endpoint nearest x if x is outside the cutoff interval.
static i64 mean_floor(i64 x, i64 theta) {
    return 2*S-x + down(Wide(theta)*theta, 6*S) - std::max<i64>(0,theta-x);
}

constexpr std::array<i64,5> shifts{0, S/4, S, 4*S, 64*S};

struct Cell {
    i64 lo,hi,mass;
    i64 second;
    std::array<i64,shifts.size()> weights;
};
struct Mesh { int parts, count, groups, jumps, inner, outer; };

static std::vector<Cell> cutoffs(i64 l, i64 r, int n) {
    std::vector<Cell> cells;
    for (int i = 0; i < n; ++i) {
        i64 lo = down(Wide(n)*B*S, n*S+(i+1)*(r-S));
        i64 hi = up(Wide(n)*B*S, n*S+i*(l-S));
        i64 arg = down(Wide(n)*B*(l-S), n*S+(i+1)*(l-S));
        i64 arg_r = down(Wide(n)*B*(r-S), n*S+(i+1)*(r-S));
        // The void probability divided by time is positive, decreasing
        // and convex. Integrate its chord against a nonnegative affine
        // majorant. The factor 1/l is taken out in panel().
        i64 mass = up(2*Wide(upper_exp(arg))*r + Wide(l)*upper_exp(arg_r), 3*r);
        Cell cell{lo,hi,mass,0,{}};
        // Independently average the time of the second-lowest previous
        // point. Conditional on the void below the first cutoff, at most
        // one point is allowed up to the second cutoff.
        constexpr int N = 256;
        for (int j = 0; j < N; ++j) {
            i64 low = down(Wide(N)*S*S,N*S+(j+1)*(r-S));
            i64 high = up(Wide(N)*S*S,N*S+j*(l-S));
            i64 a = std::max<i64>(0,down(Wide(l-S)*(low-hi),S));
            i64 b = std::max<i64>(0,up(Wide(r-S)*(high-lo),S));
            i64 w = std::min(S,up(Wide(S+a)*upper_exp(a),S));
            cell.second += w;
            i64 shift = 0;
            if (b) {
                i64 delta = up(Wide(high)*high-Wide(lo)*lo,6*S);
                shift = up(Wide(b)*up(Wide(r-S)*delta,S),S+b);
            }
            // Upper chord for the convex positive part at the shifted
            // intercept. On one side dropping the shift is already safe.
            require(shift <= shifts.back(), "shift range");
            int k = 1;
            while (shifts[k] < shift) ++k;
            i64 width = shifts[k]-shifts[k-1];
            cell.weights[k-1] += up(Wide(w)*(shifts[k]-shift),width);
            cell.weights[k] += up(Wide(w)*(shift-shifts[k-1]),width);
        }
        cell.second = up(Wide(cell.second)*cell.mass,N*S);
        for (auto& q : cell.weights) q = up(Wide(q)*cell.mass,N*S);
        cells.push_back(cell);
    }
    return cells;
}

// Bound at a height node, averaged over this group's subintervals of
// the uniform variable. The unnormalized sum includes both time endpoints.
static i64 node(i64 l, i64 r, Span s, i64 dist, int sign, const Grid& grid,
                const std::vector<Cell>& u, int start, int end) {
    i64 low = u[end-1].lo;
    i64 x = 2*S + sign*dist;
    i64 phi = std::max<i64>(0, s.d*(S/100000)-dist);
    i64 h = sign*(4*S/3+score(x)-x) + (sign > 0 ? 2 : 0);
    // Add independent centered jumps to extend to rate r-1 above low.
    i64 base = -sign*mean_floor(x,low) + (sign < 0);
    h += up(Wide(r-S)*base,S);
    // Chord error for C(v) on [l,r].
    h += up(Wide(std::abs(s.a))*(r-l)*(r-l),4*K*S);
    auto endpoint = [&](i64 v) {
        return h + up(-Wide(sign)*v*(s.a*v+s.z*S),K*S) - down(Wide(v)*phi,S);
    };
    i64 left = endpoint(l), right = endpoint(r);
    Hinge hinge(grid.J,grid.rates(x,low,r-S,sign));
    Wide sum = 0;
    for (int j = start; j < end; ++j) {
        const auto& cell = u[j];
        i64 lo = cell.lo, hi = cell.hi;
        i64 m = sign > 0 ? mean_floor(x,std::clamp(x,lo,hi))+1
                         : -std::min(mean_floor(x,lo),mean_floor(x,hi));
        i64 off1 = left + up(Wide(l-S)*m,S);
        i64 off2 = right + up(Wide(r-S)*m,S);
        auto pair = [&](i64 delta) {
            return hinge.at(off1+delta) + hinge.at(off2+delta);
        };
        if (sign < 0) {
            sum += up(Wide(pair(0))*(x <= S ? cell.mass : cell.second), S);
        } else {
            for (int k = 0; k < int(shifts.size()); ++k)
                if (cell.weights[k] > 0) sum += up(Wide(pair(shifts[k]))*cell.weights[k],S);
        }
    }
    return small(sum);
}

// Distance nodes, with a separate mesh on the triangle. On the other
// intervals the expected hinge is convex and plain trapezoids suffice.
static Vec distances(int sign, i64 d, i64 r, Mesh mesh) {
    Vec points{0};
    auto append = [&](i64 b, int n) {
        i64 a = points.back();
        if (b == a) return;
        require(a < b && n > 0, "height mesh");
        for (int i = 1; i <= n; ++i) points.push_back(a+(b-a)*i/n);
    };
    append(d, int((Wide(d)*r*mesh.inner)/(Wide(S)*S))+1);
    append(3*S/10, 7*mesh.outer);
    append(65*S/100, 7*mesh.outer);
    append(S, 4*mesh.outer);
    append(12*S/10, 2*mesh.outer);
    append(2*S, 6*mesh.outer);
    if (sign > 0) {
        append(3*S, 4*mesh.outer);
        append(4*S, 4*mesh.outer);
    }
    return points;
}

static i64 panel(i64 l, i64 r, Mesh mesh) {
    auto span = std::find_if(spans.begin(),spans.end(),[&](Span s){return l < s.end*S;});
    require(span != spans.end() && l < r && r <= span->end*S, "time mesh");
    i64 d = span->d*(S/100000);
    auto cuts = cutoffs(l,r,mesh.count);
    Grid grid(mesh.jumps);
    i64 integral = 0;
    for (int sign : {-1,1}) {
        auto points = distances(sign,d,r,mesh);
        for (int g = 0; g < mesh.groups; ++g) {
            int start = g*mesh.count/mesh.groups;
            int end = (g+1)*mesh.count/mesh.groups;
            i64 weight = 0;
            for (int j = start; j < end; ++j) weight += cuts[j].mass;
            i64 prev = 0;
            for (int j = 0; j < int(points.size()); ++j) {
                i64 val = node(l,r,*span,points[j],sign,grid,cuts,start,end);
                if (j) {
                    i64 width = points[j]-points[j-1];
                    // Integrated interpolation error from inside_panel.
                    i64 correction = 0;
                    if (points[j] <= d) {
                        i64 b = up(Wide(width)*r,S);
                        i64 c = up(Wide(width)*(r-S),S);
                        correction = up(Wide(b)*c,6*S);
                    }
                    Wide endpoints = prev+val + up(Wide(4)*weight*correction,S);
                    integral += up(endpoints*width,4*S*mesh.count);
                }
                prev = val;
            }
        }
    }
    return up(Wide(integral)*(r-l),l);
}

static i64 band(int level, Mesh mesh) {
    require(mesh.parts > 0 && mesh.parts <= 1024 && S%mesh.parts == 0 &&
            mesh.count > 0 && mesh.count <= 512 && mesh.groups > 0 &&
            mesh.groups <= mesh.count && mesh.jumps >= 4 && mesh.jumps <= 64 &&
            mesh.inner >= 1 && mesh.inner <= 32 && mesh.outer >= 1 && mesh.outer <= 16,
            "mesh range");
    i64 lo = (S << level);
    i64 step = lo/mesh.parts;
    i64 sum = 0;
    for (int i = 0; i < mesh.parts; ++i)
        sum += panel(lo+i*step,lo+(i+1)*step,mesh);
    return sum;
}

int main(int argc, char** argv) {
    try {
        require(argc == 2, "expected mesh certificate");
        std::ifstream in(argv[1]);
        check_spans();
        i64 total = 0;
        for (int level = 0; level < 8; ++level) {
            Mesh mesh{};
            i64 limit;
            require(bool(in >> mesh.parts >> mesh.count >> mesh.groups >> mesh.jumps
                            >> mesh.inner >> mesh.outer >> limit), "invalid mesh certificate");
            i64 t = band(level,mesh);
            std::cout << "band " << level << " upper numerator " << t << std::endl;
            require(t <= limit, "band over budget");
            total += t;
        }
        in >> std::ws;
        require(in.eof(), "extra certificate data");
        std::cout << "Total upper numerator " << total << std::endl;
        // The two tails together cost less than 1/10000.
        require(Wide(75)*(total+3*S/320+S/10000) < Wide(4)*S, "insufficient lower bound");
        std::cout << "Verified expected rank above 57/25." << std::endl;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
