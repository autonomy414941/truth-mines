// Independent integer verifier for ThreeTypes.Certificate.
// See Verification.md for the interpolation and Schur complement arguments.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
// The manifest enables UBSan with no recovery. Any signed overflow aborts.
using Z = __int128_t;
constexpr int grid = 4096;                          // frequency denominator
constexpr Z refNum = 111263537, refDen = 200000000;
constexpr Z q = 3 * refDen * grid;                 // denominator of linear forms
constexpr Z scale = 10000000;                      // denominator of multipliers
constexpr int dim = 32;                            // at most 23 variables + 9 rows
using Row = array<Z,dim>;
using Mat = array<Row,dim>;
using Triple = array<int,3>;
using Orders = array<Triple,3>;                     // O[v][i] = rank of leader i
using Slot = array<array<bool,3>,3>;
using Triangle = array<Triple,3>;
constexpr Orders reciprocal{{{0,1,2},{1,0,2},{1,2,0}}};
constexpr Orders cyclic{{{0,1,2},{2,0,1},{1,2,0}}};
constexpr Triangle simplex{{{grid,0,0},{0,grid,0},{0,0,grid}}};

void require(bool ok, const char* message) {
    if (!ok) throw runtime_error(message);
}

template<typename F>
bool all3(F p) { return p(0) && p(1) && p(2); }

bool matches(const Orders& o, const Orders& model) {
    Triple p{0,1,2};
    do {
        if (all3([&](int v){ return all3([&](int i){
            return o[v][i] == model[p[v]][p[i]];
        }); })) return true;
    } while (next_permutation(p.begin(),p.end()));
    return false;
}

void checkOrders() {
    // All possible ordered triples of permutations with O[v][v]=0.
    for (int mask=0; mask<8; ++mask) {
        Orders o{};
        for (int v=0; v<3; ++v) {
            int b = (mask>>v)&1;
            o[v][(v+1)%3] = 1+b;
            o[v][(v+2)%3] = 2-b;
        }
        require(matches(o,reciprocal) != matches(o,cyclic), "unclassified orders");
    }
}

vector<Slot> positions(const Orders& o) {
    vector<Slot> slots;
    // In each ballot a nonleader follows exactly a nonempty initial
    // segment of the three leaders. Retain the Pareto condition.
    for (int ix=0; ix<27; ++ix) {
        Triple s{ix/9,ix/3%3,ix%3};
        Slot t{};
        for (int v=0; v<3; ++v)
            for (int i=0; i<3; ++i) t[v][i] = o[v][i] <= s[v];
        if (all3([&](int i){ return !all3([&](int v){return t[v][i];}); }))
            slots.push_back(t);
    }
    return slots;
}

bool past(const Slot& s, int v, int d) {
    return v!=d && all3([&](int i){return i==d || s[v][i];});
}
bool outside(const Slot& s, int d) {
    return all3([&](int v){return v==d || past(s,v,d);});
}
bool front(const Slot& s, int v) {
    return all3([&](int i){return i==v || !s[v][i];});
}

Row operator+(Row a, const Row& b) {
    for (int i=0; i<dim; ++i) a[i]+=b[i];
    return a;
}
Row operator-(Row a, const Row& b) {
    for (int i=0; i<dim; ++i) a[i]-=b[i];
    return a;
}
Row operator*(Z c, Row a) {
    for (Z& x:a) x*=c;
    return a;
}

enum Kind { base, nearCase, prefixCase };
struct Mode {
    Kind kind = base;
    int d = 0, v = 0, c8 = 0, branch = 0;
};

// On a triangle all of L, F, G are affine in the frequencies.
// At a hypothetical counterexample Ly >= 0 and y'Fy >= max(0,y'Gy).
// The near case instead assumes the failure of a quantitative bound
// and adds its nonnegative left side to the objective.
struct Forms {
    int n, rows;
    Mat L{}, F{}, G{};
    void outer(Mat& mat, const Row& x, const Row& y) const {
        for (int i=0; i<n; ++i) if (x[i])
            for (int j=0; j<n; ++j) mat[i][j]+=x[i]*y[j];
    }

    Forms(const Orders& o, const vector<Slot>& slots, Triple a, Mode mode) {
        n = 9+int(slots.size());
        require(n<=23,"too many slots");
        // Scaled linear coordinates x[0..2], h[0..2], b[0..2], u[slots].
        for (int i=0; i<n; ++i) L[i][i]=q;
        rows = n;
        Row T{}, N{}, H{}, B{}, M{};
        array<Z,3> A{};
        for (int i=0; i<3; ++i) {
            A[i]=a[i]*(q/grid);
            M[i]=refNum*((q-A[i])/refDen);
            M[3+i]=M[6+i]=refNum*(A[i]/refDen);
            N[i]=H[3+i]=H[6+i]=B[6+i]=q;
        }
        for (int i=9; i<n; ++i) {
            T[i]=N[i]=q;
            M[i]=refNum*(q/refDen);
        }
        auto income = [&](const Slot& s) {
            Row z{};
            for (int v=0; v<3; ++v) for (int i=0; i<3; ++i) {
                if (s[v][i]) z[i]+=A[v];
                if (past(s,v,i)) z[6+i]+=A[v];
                if (v!=i && outside(s,i)) z[3+i]+=A[v];
            }
            return z;
        };
        auto weight = [&](auto pred) {
            Row z{};
            for (int i=9; i<n; ++i) if (pred(slots[i-9])) z[i]=q;
            return z;
        };
        for (int i=0; i<3; ++i) {
            Slot s{};
            for (int v=0; v<3; ++v)
                for (int j=0; j<3; ++j) s[v][j]=o[v][j]<o[v][i];
            Row D=income(s)-M;
            for (int v=0; v<3; ++v)
                for (int j=9; j<n; ++j) if (!slots[j-9][v][i]) D[j]+=A[v];
            L[rows++]=D;
        }
        L[rows++]=T-B;
        for (int d=0; d<3; ++d)
            L[rows++]=weight([&](const Slot& s){return !outside(s,d);})-L[6+d];

        for (int i=9; i<n; ++i) {
            Row gain=income(slots[i-9])-M;
            for (int j=9; j<n; ++j) gain[j]+=q/2;
            outer(F,L[i],gain);
        }
        if (mode.kind==base) return;
        if (mode.kind==nearCase) {
            require(o==reciprocal,"wrong pattern for near case");
            // Centers from Near in Checks.lean, scaled by 100000.
            // Box in Absorb.lean reverses the weight order.
            constexpr Triple xc{12085,20147,21094}, ac{18241,38808,42951};
            Mat extra{};
            for (int i=0; i<3; ++i) {
                require(abs(100000*a[i]-ac[i]*grid)<=150*grid,"outside near box");
                Row D=L[i];
                for (int j=0; j<n; ++j) D[j]-=xc[i]*(N[j]/100000);
                outer(extra,D,D);
            }
            Row r{};
            for (int j=0; j<n; ++j) r[j]=H[j]/80-N[j]/250000;
            outer(extra,N,r);
            for (int i=0; i<n; ++i) for (int j=0; j<n; ++j) {
                require(extra[i][j]%50==0,"near scale");
                F[i][j]+=extra[i][j]/50;
            }
            return;
        }
        int d=mode.d, v=mode.v, w=3-d-v;
        Z alpha=A[v], beta=A[w], gamma=A[d];
        require(o[v][w]==1 && alpha<=gamma+mode.c8*(q/8),"bad prefix order");
        Z num=7*q-17*beta-3*mode.c8*(q/8);
        require(num>=0 && num%48==0,"bad prefix coefficient");
        Z k=num/48;
        auto times = [&](Z x,const Row& indicator) {
            Row ret{};
            for (int i=0; i<n; ++i) {
                require(indicator[i]%q==0,"indicator scale");
                ret[i]=x*(indicator[i]/q);
            }
            return ret;
        };
        Row b=L[6+d];
        Row first=weight([&](const Slot& s){return front(s,w);});
        Row U=(mode.branch&1) ? first : b;
        Row cap=times(alpha,weight([&](const Slot& s){return !s[v][d];}));
        Row baseline{};
        for (int i=0; i<3; ++i) baseline[i]=A[i];
        baseline[w]+=alpha;
        Row m=M-baseline-times(gamma,T);
        Row t1=first-b, t2=cap-m-times(2*k,U);
        L[rows++]=(mode.branch&1) ? (-1)*t1 : t1;
        L[rows++]=(mode.branch&2) ? (-1)*t2 : t2;
        outer(G,U,(mode.branch&2) ? cap-times(k,U) : m+times(k,U));
        outer(G,times(-alpha,b),weight([&](const Slot& s){return !past(s,v,d);}));
        for (int i=9; i<n; ++i) {
            const Slot& s=slots[i-9];
            if (!front(s,w) || s[v][d]) continue;
            // An affine upper bound for the positive part, checked
            // coefficient by coefficient against zero and the argument.
            Row e{}, z=income(s)-baseline;
            if (past(s,v,d)) z[6+d]-=alpha;
            for (int j=0; j<3; ++j) {
                if (j!=d && s[d][j]) e[j]+=gamma;
                if (past(s,d,j)) e[6+j]+=gamma;
            }
            if (!mode.c8 && front(s,v) && s[d][w]) e[w]-=alpha;
            for (int j=0; j<n; ++j)
                require(e[j]>=0 && e[j]>=z[j],"prefix error bound");
            outer(G,L[i],(-3)*e);
        }
    }
};

// A division to an integer introduces less than one unit of error in
// each entry. Subtract the current dimension from each diagonal entry
// so the rounded matrix is a lower bound in the positive semidefinite order.
void positive(Mat& a, int n) {
    constexpr Z bound=Z(1000000000)*1000000000;
    for (int i=0; i<n; ++i) for (int j=i; j<n; ++j) {
        a[i][j]=(a[i][j]+a[j][i])/(10*bound);
        if (i==j) a[i][i]-=n;
    }
    for (int k=0; k<n; ++k) {
        require(a[k][k]>0,"nonpositive pivot");
        for (int i=k; i<n; ++i)
            require(-bound<=a[k][i] && a[k][i]<=bound,"large Schur entry");
        for (int i=k+1; i<n; ++i) {
            for (int j=i; j<n; ++j) a[i][j]-=a[k][i]*a[k][j]/a[k][k];
            a[i][i]-=n-1-k;
        }
    }
}

struct Multipliers {
    Mat W{};
    Z p;
    Multipliers(istream& stream, int rows, bool hasPrefix) {
        int precision=0;
        require(bool(stream>>precision) && precision>=0 && precision<=7,"missing precision");
        int64_t den=1;
        for (int i=0; i<precision; ++i) den*=10;
        int64_t v=0;
        require(bool(stream>>v) && v>=0 && v<=den && (hasPrefix || v==0),"bad mixing weight");
        p=(scale/den)*v;
        Z total=0;
        for (int i=0; i<rows; ++i) for (int j=i; j<rows; ++j) {
            require(bool(stream>>v) && v>=0 && v<=200*den,"bad product weight");
            Z x=(scale/den)*v;
            W[i][j]=W[j][i]=x;
            total+=(i==j ? x : 2*x);
        }
        require(total<=200*scale,"oversized multiplier matrix");
    }
};

struct Verifier {
    istream& in;
    long long leaves=0, splits=0, nearCount=0, usesPrefix=0, simple=0, matrices=0, vertices=0;
    using Key = array<int,7>;
    map<Key,Multipliers> cache;

    explicit Verifier(istream& stream) : in(stream) {}

    // Tangent planes of t/(1-t) at the centroid.
    void simpleCase(const Triangle& t) {
        constexpr Z d=3*grid;
        Row s{};
        Z den=1;
        for (int i=0; i<3; ++i) {
            s[i]=t[0][i]+t[1][i]+t[2][i];
            require(s[i]<d,"degenerate triangle");
            den*=(d-s[i])*(d-s[i]);
        }
        for (const auto& a:t) {
            Z num=0;
            for (int i=0; i<3; ++i)
                num+=(3*a[i]*d-s[i]*s[i])*(den/((d-s[i])*(d-s[i])));
            require(refNum*num>=refDen*den,"leader bound failed");
        }
        ++simple;
    }

    void certify(const Triangle& t, const Orders& o, const vector<Slot>& slots, Mode mode) {
        array<Forms,3> f{Forms(o,slots,t[0],mode),Forms(o,slots,t[1],mode),
                         Forms(o,slots,t[2],mode)};
        int n=f[0].n, m=f[0].rows;
        array<const Multipliers*,3> w{};
        for (int i=0; i<3; ++i) {
            Key key{t[i][0],t[i][1],mode.kind,mode.d,mode.v,mode.c8,mode.branch};
            auto [it,inserted]=cache.try_emplace(key,in,m,mode.kind==prefixCase);
            if (inserted) ++vertices;
            w[i]=&it->second;
        }
        // Products W[j] L[k]. Only the last few rows of L can be dense.
        Mat wl[3][3]{};
        for (int j=0; j<3; ++j) for (int k=0; k<3; ++k)
            for (int r=0; r<m; ++r) for (int b=0; b<n; ++b) {
                Z x=f[k].L[r][b];
                if (x==0) continue;
                for (int a=0; a<m; ++a) wl[j][k][a][b]+=w[j]->W[a][r]*x;
            }
        // Degree-three Bernstein coefficients, up to a common positive
        // scalar. Sum all six orders, with repetitions also for ties.
        for (int u=0; u<3; ++u) for (int v=u; v<3; ++v) for (int z=v; z<3; ++z) {
            Triple ix{u,v,z}, perm{0,1,2};
            Mat M{};
            do {
                int i=ix[perm[0]], j=ix[perm[1]], k=ix[perm[2]];
                for (int a=0; a<n; ++a) for (int b=0; b<n; ++b)
                    M[a][b]+=w[j]->p*f[i].G[a][b]-scale*f[i].F[a][b];
                for (int r=0; r<m; ++r) for (int a=0; a<n; ++a) {
                    Z x=f[i].L[r][a];
                    if (x==0) continue;
                    for (int b=0; b<n; ++b) M[a][b]-=x*wl[j][k][r][b];
                }
            } while (next_permutation(perm.begin(),perm.end()));
            positive(M,n);
            ++matrices;
        }
    }

    static Triple midpoint(Triple a, Triple b) {
        for (int i=0; i<3; ++i) {
            require((a[i]+b[i])%2==0,"mesh exhausted");
            a[i]=(a[i]+b[i])/2;
        }
        return a;
    }

    void node(const Triangle& t, const Orders& o, const vector<Slot>& slots, int depth) {
        char kind=0;
        require(bool(in>>kind),"missing triangle");
        if (kind=='S') {
            require(depth<12,"subdivision too deep");
            ++splits;
            auto [a,b,c]=t;
            Triple x=midpoint(a,b), y=midpoint(b,c), z=midpoint(a,c);
            for (Triangle h:{Triangle{a,x,z},Triangle{b,y,x},Triangle{c,z,y},Triangle{x,y,z}})
                node(h,o,slots,depth+1);
            return;
        }
        ++leaves;
        if (kind=='L') simpleCase(t);
        else if (kind=='B') certify(t,o,slots,{base});
        else if (kind=='N') {
            ++nearCount;
            certify(t,o,slots,{nearCase});
        } else if (kind=='P') {
            ++usesPrefix;
            int d=0,v=0,c8=0;
            require(bool(in>>d>>v>>c8) && d>=0 && d<3 && v>=0 && v<3 &&
                    d!=v && (c8==0 || c8==1),"bad prefix labels");
            for (int branch=0; branch<4; ++branch)
                certify(t,o,slots,{prefixCase,d,v,c8,branch});
        } else throw runtime_error("invalid triangle tag");
    }

    void run() {
        checkOrders();
        for (auto o:{reciprocal,cyclic}) {
            auto slots=positions(o);
            require(slots.size()==(o==reciprocal ? 12 : 14),"slot count");
            cache.clear();
            node(simplex,o,slots,0);
        }
        in>>ws;
        require(in.eof() && !in.bad(),"trailing input or read error");
        cout<<leaves<<" triangles after "<<splits<<" splits, "<<simple<<" leader bounds, "
            <<usesPrefix<<" prefix cases, "<<nearCount<<" near bounds\n"
            <<vertices<<" vertex witnesses, "<<matrices<<" positive definite matrices\n"
            <<"Verified ThreeTypes.Certificate\n";
    }
};

int main(int argc, char** argv) {
    try {
        require(argc==2,"expected one certificate");
        ifstream in(argv[1]);
        require(in.is_open(),"cannot open certificate");
        Verifier checker(in);
        checker.run();
        return 0;
    } catch (const exception& e) {
        cerr<<"rejected: "<<e.what()<<"\n";
        return 1;
    }
}
