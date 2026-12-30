// Conditional Fourier factors on the homogeneous periodic SU(2) cube.
// This is a finite diagnostic. It neither estimates a Fisher zero nor
// gives a bound by substituting a typical sample for an expectation.
// Example: c++ -O3 -std=c++17 -Wall -Wextra -pedantic wilson_phase.cpp -o phase
//          ./phase 8 2.18 0 0 60 12 3 80846
#include <array>
#include <vector>
#include <iostream>
#include <iomanip>
#include <random>
#include <cmath>
#include <complex>
#include <stdexcept>
#include <string>
#include <algorithm>

using std::array;
using std::vector;
using C = std::complex<double>;
constexpr double pi = 3.14159265358979323846;
constexpr double height = 11./(12*pi);

void check(bool condition, const char *what) {
    if (!condition) throw std::runtime_error(what);
}

struct Q {
    double a,b,c,d;
    Q star() const {return {a,-b,-c,-d};}
    Q operator+(Q x) const {return {a+x.a,b+x.b,c+x.c,d+x.d};}
    Q operator-(Q x) const {return {a-x.a,b-x.b,c-x.c,d-x.d};}
    Q operator*(Q x) const {
        return {a*x.a-b*x.b-c*x.c-d*x.d,
                a*x.b+b*x.a+c*x.d-d*x.c,
                a*x.c-b*x.d+c*x.a+d*x.b,
                a*x.d+b*x.c-c*x.b+d*x.a};
    }
    Q scale(double s) const {return {a*s,b*s,c*s,d*s};}
    double dot(Q x) const {return a*x.a+b*x.b+c*x.c+d*x.d;}
    double norm() const {return std::sqrt(dot(*this));}
    Q unit() const {return scale(1/norm());}
};
constexpr Q I{1,0,0,0};

struct Draw {
    std::mt19937_64 rng;
    explicit Draw(unsigned long long seed) : rng(seed) {}
    double u(){return ((rng()>>12)+.5)*0x1p-52;}
    Q haar(){
        double a = std::sqrt(-2*std::log(u())), b = 2*pi*u();
        double c = std::sqrt(-2*std::log(u())), d = 2*pi*u();
        return Q{a*std::cos(b),a*std::sin(b),c*std::cos(d),c*std::sin(d)}.unit();
    }
    Q tilted(double t){
        if (t<1.) {
            for(;;) {
                Q g=haar();
                if (u()<=std::exp(t*(g.a-1))) return g;
            }
        }
        // v=1-a. Gamma(3/2,t) proposal, remaining factor sqrt(1-v/2).
        double v;
        for(;;){
            double c=std::cos(2*pi*u());
            double l1=-std::log(u()), l2=-std::log(u());
            v=(l1+c*c*l2)/t;
            double z=u();
            if (v<=2 && z*z<=1-v/2) break;
        }
        double ct=2*u()-1, f=2*pi*u(), w=std::sqrt(v*(2-v));
        double s=std::sqrt(1-ct*ct)*w;
        return {1-v,w*ct,s*std::cos(f),s*std::sin(f)};
    }
};

C M(C z) {
    C sum=1, term=1, t=z*z/4.;
    for (int n=1;n<=180;++n) {
        term*=t/double(n*(n+1));
        sum+=term;
        if (std::abs(term)<1.e-17*std::abs(sum)) return sum;
    }
    throw std::runtime_error("Bessel range");
}
double mean_projection(double t){
    double v=t*t/4, q=1, s=1, d=0;
    for(int i=1;i<=180;++i) {
        q*=v/(i*(i+1));
        s+=q;
        d+=2*i*q;
        if(q<s*1.e-17) break;
    }
    return t==0 ? 0 : d/(s*t);
}

struct Loc {
    array<int,4> f,b;
    bool seam, chosen;
};

struct Cube {
    int L,V;
    double beta;
    Draw draw;
    vector<Loc> grid;
    vector<array<Q,4>> U;
    Cube(int l,double x,bool twist,bool cold,unsigned long long seed)
      : L(l),V(L*L*L*L),beta(x),draw(seed),grid(V),U(V) {
        for(int p=0;p<V;++p){
            int a=p, stride=1, parity=0;
            grid[p].seam=twist && p%(L*L)==0;
            for(int mu=0;mu<4;++mu){
                int c=a%L;
                a/=L;
                grid[p].f[mu]=p+(c+1==L ? 1-L : 1)*stride;
                grid[p].b[mu]=p+(c==0 ? L-1 : -1)*stride;
                if(mu) parity+=c;
                stride*=L;
                U[p][mu]=cold ? I : draw.haar();
            }
            grid[p].chosen=(parity%2==0);
        }
    }
    double sign(int p,int mu,int nu) const {
        return grid[p].seam && mu+nu==1 ? -1. : 1.;
    }
    Q staple(int p,int mu) const {
        Q W{};
        for(int nu=0;nu<4;++nu) if(nu!=mu){
            int a=grid[p].f[nu], b=grid[p].f[mu], q=grid[p].b[nu];
            Q front=U[p][nu]*U[a][mu]*U[b][nu].star();
            Q back=U[q][nu].star()*U[q][mu]*U[grid[q].f[mu]][nu];
            W=W+front.scale(sign(p,mu,nu))+back.scale(sign(q,mu,nu));
        }
        return W;
    }
    double action() const {
        double S=0;
        for(int p=0;p<V;++p) for(int mu=0;mu<4;++mu)
            for(int nu=mu+1;nu<4;++nu) {
                Q a=U[p][mu]*U[grid[p].f[mu]][nu];
                Q b=U[p][nu]*U[grid[p].f[nu]][mu];
                S+=sign(p,mu,nu)*a.dot(b);
            }
        return S;
    }
    void sweep(bool heat){
        for(int mu=0;mu<4;++mu) for(int p=0;p<V;++p) {
            Q a=staple(p,mu);
            double r=a.norm();
            Q b=(r>1.e-30) ? a.scale(1/r) : I;
            Q f=U[p][mu];
            U[p][mu]=heat ? draw.tilted(beta*r)*b : b.scale(2*f.dot(b))-f;
        }
    }
    void verify() {
        double a=action(), b=0;
        int cnt=0;
        for(int p=0;p<V;++p){
            cnt+=grid[p].chosen;
            for(int mu=0;mu<4;++mu) b+=staple(p,mu).dot(U[p][mu])/4;
        }
        check(cnt*2==V && std::abs(a-b)<2.e-10*V,"incidence or action mismatch");
        int p=L*L;
        Q S=staple(p,0), f=U[p][0];
        U[p][0]=draw.haar();
        check(std::abs(action()-a-(U[p][0]-f).dot(S))<2.e-10*V,"local variation");
        U[p][0]=f;
        sweep(false);
        check(std::abs(action()-a)<2.e-10*V,"reflection changed action");
    }
    void observe(int step){
        array<double,3> ys{.1,.18,height}, loss{};
        double delta=0, variance=0, r2=0;
        for(int p=0;p<V;++p) if(grid[p].chosen) {
            Q a=staple(p,0);
            double r=a.norm(), t=r*beta;
            check(r<=6+1.e-8,"staple length");
            double m=mean_projection(t);
            r2+=r*r;
            delta+=a.dot(U[p][0])-r*m;
            variance+=r*r*((t<1.e-5) ? .25 : 1-3*m/t-m*m);
            double den=M(t).real();
            for(int i=0;i<3;++i) {
                double cost=-std::log(std::abs(M(C(t,r*ys[i])))/den);
                double lower=.5*.31*(ys[i]*r)*(ys[i]*r)/(4+.75*t*t);
                check(cost+2.e-11>=lower,"conditional attenuation");
                loss[i]+=cost;
            }
        }
        std::cout<<step<<","<<action()/(6.*V)<<","<<2*r2/V<<","
                 <<delta/std::sqrt(variance)<<","<<variance/V;
        for(double z:loss) std::cout<<","<<z;
        std::cout<<std::endl;
    }
};

int main(int argc,char** argv){
    if(argc!=9){
        std::cerr<<"usage: phase even-L beta twist-01 cold warmup draws spacing seed\n";
        return 2;
    }
    int L=std::stoi(argv[1]),warm=std::stoi(argv[5]),n=std::stoi(argv[6]),every=std::stoi(argv[7]);
    double beta=std::stod(argv[2]);
    check(L>=4 && L<=40 && L%2==0 && beta>=0 && beta<=8 && warm>=0 && n>=0 && every>0,"range");
    Cube c(L,beta,std::stoi(argv[3])!=0,std::stoi(argv[4])!=0,std::stoull(argv[8]));
    c.verify();
    std::cout<<std::setprecision(12)<<"sweep,action_per_face,mean_r2,score_z,cond_var_per_site,"
             <<"loss_010,loss_018,loss_hstar"<<std::endl;
    for(int k=1;k<=warm+n*every;++k){
        c.sweep(true);
        if(k%2==0) c.sweep(false);
        if(k>warm && (k-warm)%every==0) c.observe(k);
    }
    c.verify();
}
