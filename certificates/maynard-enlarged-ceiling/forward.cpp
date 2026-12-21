// Exhaustive middle-range check for the 49-coordinate enlarged sieve.
// See README.md for the closed boxes, transfer inequalities and arithmetic.
// Fixed point Taylor polynomials on [-1,1]^4, total degree 2.
#include <algorithm>
#include <fstream>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
using namespace std;
using I=int64_t;
using H=__int128_t;
constexpr int bits=42;
constexpr I U=I(1)<<bits;
constexpr I cap=I(1)<<57;
struct Split {};
I bound(H v) {
    if(v>cap || v < -cap) throw Split{};
    return I(v);
}
I absval(I x) {return x<0?-x:x;}
I up(H x) {return bound((x+U-1)>>bits);}
I dn(H x) {return bound(x>>bits);}
I upmul(I x,I y) {return up(H(x)*y);}
I udiv(I x,I y) {
    if(x<0 || y<=0) throw Split{};
    return bound((H(x)*U+y-1)/y);
}
constexpr int V=4;
constexpr int C=1+V+V*(V+1)/2;
// Entries in order: constant, four linear, then upper triangular quadratic
// coefficients in row order. The last variable is the local panel variable.
struct F {
    I a[C]={};
    I e=0;
    I lnorm() const {return absval(a[1])+absval(a[2])+absval(a[3])+absval(a[4]);}
    I qnorm() const {I z=0;for(int i=5;i<C;i++) z+=absval(a[i]);return z;}
    I rad() const {return lnorm()+qnorm()+e;}
    I norm() const {return absval(a[0])+rad();}
    I lo() const {return a[0]-rad();}
    I hi() const {return a[0]+rad();}
    void check() const {if(norm()>cap || e<0) throw Split{};}
    static F raw(I c,I e=0){F r;r.a[0]=c;r.e=e;r.check();return r;}
    static F var(I c,I r,int i){F z; z.a[0]=c;z.a[i+1]=r;z.check();return z;}
    static F rat(I n,I d=1) {
        if(d<=0)throw Split{};
        H v=H(n)*U;
        return raw(bound(v/d), v%d!=0);
    }
    // Average over the local variable. The mean of its square is 1/3.
    F avg() const {
        F r=*this;
        r.a[0]+=r.a[C-1]/3;
        r.a[4]=r.a[8]=r.a[11]=r.a[13]=r.a[14]=0;
        ++r.e;r.check();
        return r;
    }
};
F operator+(const F& x,const F& y) {
    F r;
    for(int i=0;i<C;i++)r.a[i]=x.a[i]+y.a[i];
    r.e=x.e+y.e;r.check();return r;
}
F operator-(const F& x,const F& y) {
    F r;
    for(int i=0;i<C;i++)r.a[i]=x.a[i]-y.a[i];
    r.e=x.e+y.e;r.check();return r;
}
F operator*(int k,const F& x) {
    if(k<0 || k>1000)throw Split{};
    if(k && x.norm()>cap/k)throw Split{};
    F r;
    for(int i=0;i<C;i++)r.a[i]=k*x.a[i];
    r.e=k*x.e;return r;
}
F half(const F& x) {
    F r;
    for(int i=0;i<C;i++)r.a[i]=x.a[i]/2;
    r.e=x.e/2+C+1;r.check();return r;
}
F operator*(const F& x,const F& y) {
    F r;
    const I x0=x.a[0],y0=y.a[0];
    r.a[0]=dn(H(x0)*y0);
    for(int i=1;i<=V;i++) r.a[i]=dn(H(x.a[i])*y0+H(y.a[i])*x0);
    int k=1+V;
    for(int i=1;i<=V;i++)for(int j=i;j<=V;j++,k++){
        H z=H(x.a[k])*y0+H(y.a[k])*x0+H(x.a[i])*y.a[j];
        if(i!=j)z+=H(x.a[j])*y.a[i];
        r.a[k]=dn(z);
    }
    // Discarded degree 3 and 4 products, both interval remainders,
    // and less than one unit of rounding error for each retained term.
    const I xl=x.lnorm(),yl=y.lnorm(),xq=x.qnorm(),yq=y.qnorm();
    r.e=up(H(xl+xq)*yq+H(xq)*yl+H(x.e)*(absval(y0)+yl+yq+y.e)+H(y.e)*(absval(x0)+xl+xq))+C;
    r.check();return r;
}
// With d=1-xy, 1/x=y(1+d+d^2)+d^3/x.
F inv(const F& x) {
    if(x.lo()<=0) throw Split{};
    const F y=F::raw(udiv(U,x.a[0]),1);
    const F d=F::raw(U)-x*y;
    F r=y+y*(d+d*d);
    r.e+=udiv(upmul(d.norm(),upmul(d.norm(),d.norm())),x.lo());
    r.check();return r;
}
const F one=F::raw(U);
const F tau=F::var(0,U,3);

I coef[4][5][3];
bool read_witness(const char* file) {
    ifstream in(file);
    for(auto& block:coef)for(auto& row:block)for(auto& c:row)
        if(!(in>>c) || c < -500000000 || c>500000000) return false;
    in>>ws;
    return in.eof() && !in.bad();
}
const F ac=F::rat(1,50), h0=F::rat(3,20);
const F zn=F::rat(49,600), un=F::rat(1,48);
// R and D are normalized lengths. Z=49*S/600-1 is centered.
// eval returns 48 times the contracted weight, with x in [0,R].
struct Weight {
    F m[2][5][3],R,D,Z;
    Weight(const F& r,const F& d,const F& z): R(r),D(d),Z(z){
        const F delta=10*D-F::rat(9,10);
        for(int i=0;i<2;i++)for(int j=0;j<5;j++)for(int k=0;k<3;k++)
            m[i][j][k]=F::rat(coef[i][j][k],100000000)+delta*F::rat(coef[i+2][j][k],100000000);
    }
    F eval(const F& x)const {
        const F l=R-x;
        const F f=one-ac*inv(x+ac);
        const F z=Z+zn*f;
        const F u=one-2*h0*inv(l+h0);
        const F u2=2*u*u-one,u3=2*u2*u-u,u4=2*u2*u2-one;
        const F z2=2*z*z-one;
        F p[2];
        for(int i=0;i<2;i++){
            F c[3];
            for(int k=0;k<3;k++)
               c[k]=m[i][0][k]+u*m[i][1][k]+u2*m[i][2][k]+u3*m[i][3][k]+u4*m[i][4][k];
            p[i]=c[0]+z*c[1]+z2*c[2];
        }
        return F::rat(9999,10000)*(192*x+3*l+D+(48*x+l-one)*p[0]+(f-F::rat(25,98)*(z+one))*p[1]);
    }
};

F grid(int i,int n){return F::rat(i*i,n*n);}
uint64_t evals=0;
bool verify_box(const F& r,const F& d,const F& z,bool full,int n,int m){
    try{
        Weight wt(r,d,z);
        const F edge=full?r:d;
        F P=one,Q;
        // First low block [0,min(R,d)].
        for(int i=0;i<n;i++){
            const F x=edge*grid(i,n),dx=edge*F::rat(2*i+1,n*n);
            const F dens=48*dx*inv(wt.eval(x+half(dx*(one+tau))));
            Q=Q+dens.avg();
            ++evals;
        }
        if(!full){
            // Low blocks from d to (R+d)/2, together with their reflections.
            const F len=half(r-d);
            for(int i=0;i<m;i++){
                const F dx=len*F::rat(2*i+1,m*m);
                const F off=len*grid(i,m)+half(dx*(one+tau));
                const F a=(48*dx*inv(wt.eval(d+off))).avg();
                const F b=(48*dx*inv(wt.eval(r-off))).avg();
                Q=Q+a*P;
                P=P-b*Q;
                evals+=2;
                if(P.lo()<=0)return false;
            }
        }
        return (P-Q).lo()>0;
    }catch(Split&){return false;}
}
// Dyadic boxes (R,d,Z). In each full-square pass d is fixed at one endpoint.
// The two tests on Z exclude only points outside the proved range of shares.
struct Box {
    I x[3],h[3];
    int full;
    bool outside()const{
        I a=x[0]-h[0],b=x[0]+h[0],c=x[1]-h[1],e=x[1]+h[1];
        if(!full && (b<c || 125*e<3*U || 100*c>21*U))return true;
        if(full==1 && a*125>3*U)return true;
        if(full==2 && a*100>21*U)return true;
        if(H(x[2]+h[2]+U)*600*(50*(U-b)+U)<H(49)*50*(U-b)*U)return true;
        if(H(x[2]-h[2]+U)*600*(50*(U-a)+47*U)>H(49)*47*50*(U-a)*U)return true;
        return false;
    }
};

uint64_t tests=0,leaves=0;
void visit(Box b,int depth){
    if(b.outside())return;
    // Subdivision and quadrature heuristics. They do not decide acceptance.
    const I r=b.x[0],d=b.full?U:b.x[1];
    const I rate=min<I>(1000,1000*d/max<I>(1,r));
    const I size[3]={1000*b.h[0]/(U/2000+26*r/1000),
                     1000*b.h[1]/(78*U/100000+12*r/1000),
                     1000*b.h[2]/(9*U/1000+77*r/1000)};
    const int i=int(max_element(size,size+3)-size);
    if(size[i]<2800){
        F R=F::var(b.x[0],b.h[0],0),Z=F::var(b.x[2],b.h[2],2);
        F D=b.full==1?F::rat(3,125):b.full==2?F::rat(21,100):F::var(b.x[1],b.h[1],1);
        int n=35+int(56*rate/1000),m=38+int(110*(1000-rate)/1000);
        for(int t:{1050,530,260})if(size[i]<t){n*=2;m*=2;}
        ++tests;
        if(verify_box(R,D,Z,b.full,n,m)){++leaves;return;}
        if(size[i]<25)throw runtime_error("unresolved weight or transfer inequality");
    }
    if(depth>=55 || b.h[i]<2 || b.h[i]%2!=0)throw runtime_error("subdivision limit");
    b.h[i]/=2;
    b.x[i]-=b.h[i];
    visit(b,depth+1);
    b.x[i]+=2*b.h[i];
    visit(b,depth+1);
}
int main(int argc,char** argv){
    if(argc!=2 || !read_witness(argv[1])){
        cerr<<"expected one coefficient file with 60 bounded integers\n";return 2;
    }
    try{
        for(int mode:{1,2,0}){
            const uint64_t before=leaves;
            visit({{U/2,mode?0:U/8,0},{U/2,mode?0:U/8,U},mode},0);
            if(leaves==before)throw runtime_error("empty cover");
        }
    }catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
    cout<<"forward cover verified, "<<leaves<<" leaves, "<<tests
        <<" box tests, "<<evals<<" panels\n";
    return 0;
}
