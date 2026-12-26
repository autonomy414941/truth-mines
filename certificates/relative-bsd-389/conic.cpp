// Verify the 23 rows by enumerating all subgroups of the exponent-25 cube.
#include "conic.hpp"
#include <map>

namespace conic {
using Profile = std::array<int,6>;
using Flag = std::array<int,4>;
using Sheet = std::map<Flag,std::pair<Profile,int>>;

struct Field {
    // Tame relations (a,c),(0,b), cyclotomic relation gamma^h=x^i y^j.
    int a, b, c, h, i, j;
    int coord(int x,int y) const {
        int r=(x%a+a)%a;
        int s=(y-((x-r)/a)*c)%b;
        return r*b+(s<0 ? s+b : s);
    }
};

std::vector<Field> fields() {
    std::vector<Field> all;
    for (int a : {1,5,25})
        for (int b : {1,5,25})
            for (int c=0; c<b; ++c) {
                if ((25/a*c)%b) continue;
                for (int h : {1,5,25})
                    for (int i=0; i<a; ++i)
                        for (int j=0; j<b; ++j) {
                            Field f{a,b,c,h,i,j};
                            if (f.coord(25/h*i,25/h*j)==0) all.push_back(f);
                        }
            }
    return all;
}

Flag flag(const Field& f) {
    // Characters are triples of exponents mod 25. Record the order-5
    // subspace and the image of multiplication by 5 separately.
    bool hit[2][125]{};
    int total=0;
    for (int x=0; x<25; ++x)
        for (int y=0; y<25; ++y)
            for (int z=0; z<25; ++z) {
                if ((f.a*x+f.c*y)%25 || f.b*y%25 || (f.h*z-f.i*x-f.j*y)%25) continue;
                ++total;
                if (!(x%5 || y%5 || z%5)) hit[0][25*(x/5)+5*(y/5)+z/5]=true;
                hit[1][25*(x%5)+5*(y%5)+z%5]=true;
            }
    require(total==f.a*f.b*f.h, "character count");
    Flag key{};
    for (int i=0; i<2; ++i) {
        int count=1, iso=0;
        for (int a=1; a<125; ++a) if (hit[i][a]) {
            ++count;
            if (!quad(a/25,(a/5)%5,a%5)) ++iso;
        }
        require(iso%4==0, "line count");
        key[2*i+1]=iso/4;
        while (count>1) {
            require(count%5==0, "not a subspace");
            count/=5;
            ++key[2*i];
        }
    }
    return key;
}

std::vector<I> relation(const Field& f, const Matrix& m) {
    // The regular action of gamma^h - x^i y^j on two copies of the tame quotient.
    const int t=f.a*f.b, n=2*t, g=f.coord(f.i,f.j);
    std::vector<I> mat(n*n);
    const Element* blocks[]{&m.a,&m.b,&m.c,&m.d};
    for (int k=0; k<4; ++k) {
        std::vector<I> v(t);
        for (int x=0; x<size; ++x) v[f.coord(x/25,x%25)]+=(*blocks[k])[x];
        if (k==0 || k==3) --v[g];
        for (I& x : v) x=(x%small+small)%small;
        for (int r=0; r<t; ++r)
            for (int s=0; s<t; ++s) {
                int u=f.coord(r/f.b-s/f.b, r%f.b-s%f.b);
                mat[(r+(k/2)*t)*n+s+(k%2)*t]=v[u];
            }
    }
    return mat;
}

I unit_inverse(I x, I m) {
    I z=1;
    for (I e=m-m/5-1; e; e/=2, x=x*x%m) if (e%2) z=z*x%m;
    return z;
}

struct Divisors {
    Profile finite{};
    int residual=0;
};

Divisors smith(std::vector<I> mat, int n) {
    // Unit elimination at each precision, then divide the remaining
    // block by 5. Track the omitted pivots of value zero separately.
    Divisors d;
    int r=0;
    I mod=small;
    for (int e=0; e<7; ++e, mod/=5) {
        int start=r;
        for (; r<n; ++r) {
            int i=r,j=r;
            while (i<n) {
                while (j<n && mat[i*n+j]%5==0) ++j;
                if (j<n) break;
                ++i;
                j=r;
            }
            if (i==n) break;
            if (i!=r) for (int s=r; s<n; ++s) std::swap(mat[r*n+s],mat[i*n+s]);
            if (j!=r) for (int s=r; s<n; ++s) std::swap(mat[s*n+r],mat[s*n+j]);
            I* row=mat.data()+r*n;
            I inv=unit_inverse(row[r]%mod,mod);
            for (int s=r; s<n; ++s) row[s]=(row[s]%mod)*inv%mod;
            for (int t=r+1; t<n; ++t) {
                I* dest=mat.data()+t*n;
                I k=dest[r]%mod;
                if (!k) continue;
                // Lazy reduction within a pass. At most 1250 additions
                // of terms below 78125^2, so each entry stays < 8*10^12.
                for (int s=r; s<n; ++s) dest[s]+=(mod-k)*row[s];
            }
        }
        if (e>0) d.finite[e-1]=r-start;
        for (int i=r; i<n; ++i)
            for (int j=r; j<n; ++j) mat[i*n+j]=mat[i*n+j]%mod/5;
    }
    d.residual=n-r;
    return d;
}

Sheet profiles(const char* path) {
    std::ifstream in(path);
    Sheet data;
    for (int i=0; i<23; ++i) {
        Flag key;
        Profile val;
        int count;
        for (int& x : key) require((in>>x) && 0<=x && x<=6, "flag data");
        for (int& x : val) require((in>>x) && 0<=x && x<=1250, "profile data");
        require((in>>count) && count>0 && count<=2607, "field multiplicity");
        require(data.emplace(key,std::make_pair(val,count)).second, "repeated flag");
    }
    require(!(in>>std::ws).bad() && in.eof(), "extra profile data");
    return data;
}

void check_field(const Field& f, const Divisors& div, Sheet& expected) {
    const Flag key=flag(f);
    auto it=expected.find(key);
    require(it!=expected.end(), "unlisted flag");
    require(div.residual==2, "wrong number of factors at precision seven");
    const auto& val=div.finite;
    require(val==it->second.first, "incorrect elementary divisors");
    --it->second.second;

    // Compare against the independent orbit sum formula.
    const auto [r,c,s,d]=key;
    const int order[4]={1,5,25,125};
    int h=2*((order[r]-1)/4+c+(r ? order[r-1] : 0)*((order[s]-1)/4+d)-r-s);
    for (int j=0; j<6; ++j) h-=(j+1)*val[j];
    require(h==0, "analytic order mismatch");
}

void check(const Matrix& gamma, Sheet expected, bool bad_profile) {
    const Matrix fifth_power=fifth(gamma);
    const Matrix top=fifth(fifth_power);
    auto list=fields();
    require(list.size()==2607, "subgroup enumeration");
    // Swap elementary divisors without altering the order or the number
    // of generators in the unique full cube (negative control).
    if (bad_profile) {
        auto& row=expected.at({3,6,3,6}).first;
        row[0]+=2; row[1]-=4; row[2]+=2;
    }
    // Check the top field first in both the positive and negative run.
    auto top_field=std::find_if(list.begin(),list.end(),[](const Field& f) {
        return f.a*f.b*f.h==15625;
    });
    require(top_field!=list.end(), "missing top field");
    check_field(*top_field,smith(relation(*top_field,top),1250),expected);
    list.erase(top_field);
    std::vector<Divisors> result(list.size());
    #pragma omp parallel for schedule(dynamic) num_threads(4)
    for (int i=0; i<int(list.size()); ++i) {
        const Field& f=list[i];
        const Matrix& m=(f.h==1 ? gamma : (f.h==5 ? fifth_power : top));
        result[i]=smith(relation(f,m),2*f.a*f.b);
    }
    for (std::size_t i=0; i<list.size(); ++i) check_field(list[i],result[i],expected);
    for (const auto& row : expected) require(row.second.second==0, "wrong field count");
    std::cout << "Verified 2607 subfields, 23 rows, all Smith profiles and orbit lengths.\n";
}
} // namespace conic

int main(int argc,char** argv) {
    using namespace conic;
    try {
        require(argc==4 || argc==5, "expected symbol, action, profiles and optional control");
        std::string flag=(argc==5 ? argv[4] : "");
        require(flag.empty() || flag=="--bad-action" || flag=="--bad-profile", "unknown control");
        int points=1;
        for (int x=0; x<151; ++x)
            for (int y=0; y<151; ++y)
                if ((y*y+y-x*x*x-x*x+2*x)%151==0) ++points;
        require(points==162, "point count at 151");
        Polynomial p=distribution(argv[1]);
        check_directions(p);
        Matrix gamma=read_action(argv[2],p,flag=="--bad-action");
        check(gamma,profiles(argv[3]),flag=="--bad-profile");
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "Rejected: " << e.what() << '\n';
        return 1;
    }
}
