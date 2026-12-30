// Fixed-point exclusion for capped cubic plus quartic in dimension four.
// Compile with g++ -O3 -std=c++17. Floor arithmetic using integer division.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
using z=int64_t;
using W=__int128;
constexpr int bits=43;
constexpr z one=z(1)<<bits,bound=z(1)<<61;
z sh(W a){ W b=a>>bits; assert(b<=bound && b>=-bound); return z(b); }
z divdown(z a,z b){assert(b>0);return a<0?(a-b+1)/b:a/b;}
struct I{
    z l,h;
    I(z a=0):l(sh(W(a)*one*one)),h(l){}
    I(z a,z b):l(a),h(b){assert(l<=h && h<=bound && l>=-bound);}
    I mid()const {z m=l+(h-l)/2;return {m,m};}
    double val()const{return double(l+h)/(2*one);}
};
I operator +(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator -(I a){return {-a.h,-a.l};}
I operator -(I a,I b){return a+(-b);}
I operator *(I a,z b){assert(b>=0 && b<=1000);return {sh(W(a.l)*b*one),sh(W(a.h)*b*one)};}
I operator *(z b,I a){return a*b;}
I operator *(I a,I b){
  W x=W(a.l)*b.l,y=W(a.h)*b.l,t=W(a.l)*b.h,u=W(a.h)*b.h;
  return {sh(min(min(x,y),min(t,u))),-sh(-max(max(x,y),max(t,u)))};
}
I operator /(I a,z b){return {divdown(a.l,b),-divdown(-a.h,b)};}
I rec(I a){
    assert(a.l>0);return {z((W(one)*one)/a.h),z((W(one)*one+a.l-1)/a.l)};
}
I sq(I a){
    I b=a*a;b.l=max(b.l,z(0));return b;
}
bool intersect(I &a,I b){
    a.l=max(a.l,b.l);a.h=min(a.h,b.h);
    return a.l<=a.h;
}
constexpr int step=16,order=10;
I c,C,Nmax,Nmin,lo(0);
struct st{I u,v,N,Q,J;};
struct jet{I u[order+2],v[order+2],u2[order+1],u3[order+1],u4[order+1],F[order+1];};
I dot(I*a,I*b,int i){I z;for(int j=0;j<=i;j++)z=z+a[j]*b[i-j];return z;}
void coeff(jet&q,I u,I v,I t,I A,I m){
    q.u[0]=u;q.v[0]=v;
    I rt=rec(t),p=u.mid(),c2=2*c;
    for(int k=0;k<=order;k++){
        q.u2[k]=dot(q.u,q.u,k);q.u3[k]=dot(q.u,q.u2,k);q.u4[k]=dot(q.u2,q.u2,k);
        if(!k){
            // Expand the cubic around p, factoring the first increment.
            q.F[0]=p*(m-3*p/2-c2*p*p)+(u-p)*(m-3*(u+p)/2-c2*(u*u+u*p+p*p));
        }else{
            I r2=dot(q.u+1,q.u+1,k-2),r3=dot(q.u+1,q.u2+1,k-2);
            q.F[k]=(m-3*u-3*c2*u*u)*q.u[k]-3*r2/2-c2*(u*r2+r3);
        }
        q.u[k+1]=q.v[k]/(step*(k+1));
        q.v[k+1]=(A*(q.F[k]+(k?rt*q.F[k-1]/step:I(0)))-rt*(k+3)*q.v[k])/(step*(k+1));
    }
}
I weight(I*g,I t,int k){
    I r=t*t*t*g[k];
    if(k>=1)r=r+3*t*t*g[k-1]/step;
    if(k>=2)r=r+3*t*g[k-2]/(step*step);
    if(k>=3)r=r+g[k-3]/(step*step*step);
    return r/(step*(k+1));
}
struct rem{st r;};
constexpr int maxstep=step*20;
rem R[maxstep];
void init(){
    for(int i=0;i<maxstep;i++){
        I t=I(1)+I(i)/step+I(0,one/step);
        jet q;
        coeff(q,I(0,one),I(-3*one,0),t,I(0,2*one),I(0,one));
        R[i].r={q.u[order+1],q.v[order+1],weight(q.u2,t,order),weight(q.u4,t,order),weight(q.u3,t,order)};
    }
}
st advance(st y,I t,I A,I m,int i){
    jet q;
    coeff(q,y.u,y.v,t,A,m);
    st z=R[i].r;
    z.u=z.u+y.u+q.u[1];
    z.v=z.v+(I(1)-3*rec(t)/step)*y.v+A*q.F[0]/step;
    for(int k=2;k<=order;k++){z.u=z.u+q.u[k];z.v=z.v+q.v[k];}
    z.N=z.N+y.N;z.J=z.J+y.J;z.Q=z.Q+y.Q;
    for(int k=0;k<order;k++){
        z.N=z.N+weight(q.u2,t,k);
        z.Q=z.Q+weight(q.u4,t,k);
        z.J=z.J+weight(q.u3,t,k);
    }
    return z;
}
long long boxes=0,steps=0,reasons[20]={};
int worst=0;
I mlo,mhi,Alo,Ahi;
int check(I A,I m,int depth){
    if(m.l>mhi.h || m.h<mlo.l || A.l>Ahi.h || A.h<Alo.l)return 1;
    I M=I(Nmin.l,Nmax.h)*rec(sq(A));
    I Q=(I(3)/2+2*c-m)*rec(2*c);
    if(((I(1)+c)*Q-2*m*M).l>0)return 2;
    if((sq(2*m)*M-Q*sq(I(1)+c)).l>0)return 3;
    I q=I(1)/4;
    st y={I(1),I(0),q,q,q};
    for(int i=0;i<maxstep;i++){
        I t=I(1)+I(i)/step;
        steps++;
        z upper=y.u.h;
        y=advance(y,t,A,m,i);
        if(!intersect(y.u,I(0,upper)) || !intersect(y.v,I(-3*one,0)))return 4;
        if(y.N.l>M.h)return 5;
        if(y.Q.l>Q.h|| (y.Q+sq(y.u)*(M-y.N)).h<Q.l)return 6;
        t=t+I(1)/step;
        I L=2*m;
        I s=y.u*(I(1)+c*y.u);
        if((L*y.N-y.J-c*y.Q).l>0 && (L-s).l>0)return 7;
        if((L*M-y.J-c*y.Q-s*(M-y.N)).l>0)return 8;
        if((L*M-y.J-c*y.Q).h<0)return 9;
        if(y.u.h-y.u.l>one/8||y.v.h-y.v.l>one/4)break;
    }
    if(depth>=50) {
        printf("unresolved A %.13f m %.13f u %.12g width %.3g N %.12g Q %.12g\n",A.val(),m.val(),y.u.val(),double(y.u.h-y.u.l)/one,y.N.val(),y.Q.val());
        exit(1);
    }
    return 0;
}
void scan(I A,I m,int depth=0){
    boxes++;
    worst=max(worst,depth);
    int r=check(A,m,depth);
    if(r){reasons[r]++;return;}
    if(A.h-A.l>=3*(m.h-m.l)){
        z a=A.mid().l;scan(I(A.l,a),m,depth+1);scan(I(a,A.h),m,depth+1);
    }else{
        z b=m.mid().l;scan(A,I(m.l,b),depth+1);scan(A,I(b,m.h),depth+1);
    }
}
int main(int argc,char**argv){
    static_assert((-3>>1)==-2);
    assert(argc==3 && atoi(argv[1])>0 && atoi(argv[1])<500 && atoi(argv[2])>74000 && atoi(argv[2])<100000);
    c=I(atoi(argv[1]))/1000;C=I(atoi(argv[2]))/1000000;
    I G=I(74184)/1000000,p=I(z(W(3141592)*one/1000000),z(W(3141593)*one/1000000)+1);
    assert(c.l>0 && c.h<one/2 && C.l>G.h && (C-G*(I(1)+c)).h<0);
    I omega=2*sq(p);
    Nmax=rec(omega*sq(C));
    Nmin=rec(omega*sq(G*(I(1)+c)));
    mhi=(I(1)+c)/2;
    mlo=C*(C-G)*(16*sq(p))*rec(3*c);
    // A^2 = 2c * radial fourth moment / (3/2+2c-m)
    // fourth moment >= 4m^2 N_min/(1+c)^2 and <= N_max
    I amin=8*c*sq(mlo)*Nmin*rec(sq(I(1)+c)*(I(3)/2+2*c-mlo));
    I amax=2*c*Nmax*rec(I(3)/2+2*c-mhi);
    z i=0;while((i+1)*(i+1)*(one/4096)<=amin.l)i++;
    z j=0;while(j*j*(one/4096)<amax.h)j++;
    Alo=I(i)/64;Ahi=I(j)/64;
    printf("c,C %.6f %.6f N %.7f %.7f m %.7f %.7f A %.7f %.7f\n",c.val(),C.val(),Nmin.val(),Nmax.val(),mlo.val(),mhi.val(),Alo.val(),Ahi.val());fflush(stdout);
    assert(Alo.l>0 && Ahi.h<=2*one && mlo.l>0 && mhi.h<=one);
    init();
    scan(I(Alo.l,Ahi.h),I(mlo.l,mhi.h));
    printf("passed %lld boxes %lld steps depth %d\n",boxes,steps,worst);
    for(int i=1;i<=9;i++)printf("%d=%lld ",i,reasons[i]);
    puts("");
}
