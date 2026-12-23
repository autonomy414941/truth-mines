// Flow and gradient for the model problem
//   (x d_x + kap + d_tau) F_x = g(x) F^p on 0 <= x <= 1, F(0,tau) = a(tau), F antiperiodic in tau with full period T,
// with g = 1 (weight = 0) or g = (1-x)^{-(p-1)} (weight = 1, not usable up to x = 1).
// Method: Taylor series in x up to X0, then Runge-Kutta 4 in log x with the linear part integrated exactly (stable for high harmonics).
// Only half a period is stored (n points); harmonics above n/2 are removed from the right-hand side.
// eval() returns log(<F^{p+1}>(x1) / <F^{p+1}>(0)) and its gradient in a (reverse mode on a tape). Exact profiles have F(1,.) = 0, value -infinity.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <chrono>
#include <algorithm>
using namespace std;
typedef vector<double> V;
typedef vector<vector<double>> M2;
static int n=64,p=7,K=16;
static double kap=1./3;
static int weight=0,obj=0;
struct Tape {
  V val,adj;
  struct Op {
    int t,o,a,b;
    double c;
    const double*M;
  };
  vector<Op> ops;
  int cnt=0;
  void clear() {
    val.clear();
    ops.clear();
    cnt=0;
  }
  int nw() {
    val.resize((cnt+1)*n,0.0);
    return cnt++;
  }
  void mul(int o,int a,int b,double c) {
    double*O=&val[o*n],*A=&val[a*n],*B=&val[b*n];
    for (int i=0;i<n;i++)
      O[i]+=c*A[i]*B[i];
    ops.push_back({0,o,a,b,c,0});
  }
  void lin(int o,int a,const double*M,double c) {
    double*O=&val[o*n],*A=&val[a*n];
    for (int i=0;i<n;i++) {
      double s=0;
      const double*m=M+i*n;
      for (int j=0;j<n;j++)
        s+=m[j]*A[j];
      O[i]+=c*s;
    }
    ops.push_back({1,o,a,0,c,M});
  }
  void add(int o,int a,double c) {
    double*O=&val[o*n],*A=&val[a*n];
    for (int i=0;i<n;i++)
      O[i]+=c*A[i];
    ops.push_back({2,o,a,0,c,0});
  }
  void back() {
    for (int q=(int)ops.size()-1;q>=0;q--) {
      Op&u=ops[q];
      double*O=&adj[u.o*n],*A=&adj[u.a*n];
      if (u.t==0) {
        double*B=&adj[u.b*n],*x=&val[u.a*n],*y=&val[u.b*n];
        for (int i=0;i<n;i++) {
          double s=u.c*O[i];
          double xi=x[i],yi=y[i];
          A[i]+=s*yi;
          B[i]+=s*xi;
        }
      } else if (u.t==1) {
        for (int i=0;i<n;i++) {
          double s=u.c*O[i];
          const double*m=u.M+i*n;
          for (int j=0;j<n;j++)
            A[j]+=s*m[j];
        }
      } else
        for (int i=0;i<n;i++)
          A[i]+=u.c*O[i];
    }
  }
};
struct Ops {
  vector<V> inv;
  V D,P;
  double T;
  int jm;
  // antiperiodic functions on half a period: n points, full grid N=2n, odd harmonics up to jm
  static V reduce(const V&r) {
    int N=2*n;
    V m(n*n);
    for (int i=0;i<n;i++)
      for (int j=0;j<n;j++)
        m[i*n+j]=r[((i-j)%N+N)%N]-r[((i-j-n)%N+N)%N];
    return m;
  }
  void build(double T_) {
    T=T_;
    int N=2*n;
    jm=N/4;
    inv.assign(K+1,V());
    static vector<V> cs,sn;
    static int cn=0;
    if (cn!=n) {
      cn=n;
      cs.assign(jm+1,V());
      sn=cs;
      for (int j=1;j<=jm;j+=2) {
        cs[j].resize(N);
        sn[j].resize(N);
        for (int d=0;d<N;d++) {
          double ph=2*M_PI*((long)j*d%N)/N;
          cs[j][d]=cos(ph);
          sn[j][d]=sin(ph);
        }
      }
    }
    for (int k=0;k<=K;k++) {
      V r(N,0.0);
      double l=k+kap;
      for (int j=1;j<=jm;j+=2) {
        double w=2*M_PI*j/T,q=2/(l*l+w*w)/N;
        for (int d=0;d<N;d++)
          r[d]+=q*(l*cs[j][d]+w*sn[j][d]);
      }
      inv[k]=reduce(r);
    }
    V r(N,0.0),q(N,0.0);
    for (int j=1;j<=jm;j+=2) {
      double w=2*M_PI*j/T;
      for (int d=0;d<N;d++) {
        r[d]-=2*w*sn[j][d]/N;
        q[d]+=2*cs[j][d]/N;
      }
    }
    D=reduce(r);
    P=reduce(q);
  }
};
// F^p coefficient list: powers by repeated Cauchy products
struct Pow {
  Tape&t;
  vector<int> f;
  vector<vector<int>> pw;
  Pow(Tape&t):t(t) {
    pw.assign(p+1,{});
  }
  int coef(int q,int k) {
    // coefficient k of F^q (q>=2), requires f[0..k]
    if (q==1)
      return f[k];
    if ((int)pw[q].size()>k)
      return pw[q][k];
    int a=q%2?q-1:q/2,b=q-a;
    if (q==6) {
      a=4;
      b=2;
    }
    for (int i=0;i<=k;i++) {
      coef(a,i);
      coef(b,i);
    }
    int o=t.nw();
    for (int i=0;i<=k;i++)
      t.mul(o,a==1?f[i]:pw[a][i],b==1?f[k-i]:pw[b][k-i],1.0);
    pw[q].push_back(o);
    return o;
  }
};
static double gfun(double x) {
  return weight?pow(1-x,-(p-1)):1;
}
static void gser(double x0,V&g) {
  g.assign(K+1,0);
  if (!weight) {
    g[0]=1;
    return;
  }
  double c=pow(1-x0,-(p-1));
  for (int k=0;k<=K;k++) {
    g[k]=c;
    c*=(p-1+k)/((k+1)*(1-x0));
  }
}
static double sup(const V&v,int o) {
  double m=0;
  for (int i=0;i<n;i++)
    m=max(m,fabs(v[o*n+i]));
  return m;
}
extern V lastF;
static double X0=.02;
static int NST=300;
// start of the RK stage and number of steps in log x, fixed during one optimisation
struct Exp {
  V E1;
  double h;
  void build(const Ops&L,double h_) {
    h=h_;
    int N=2*n;
    V r(N,0.0);
    for (int j=1;j<=L.jm;j+=2) {
      double w=2*M_PI*j/L.T;
      for (int d=0;d<N;d++)
        r[d]+=2*cos(2*M_PI*((long)j*d%N)/N-w*h/2)/N;
    }
    double c=exp(-kap*h/2);
    for (auto&v:r)
      v*=c;
    E1=Ops::reduce(r);
  }
};
static void npow(Tape&t,int f,int&o,double c) {
  int a=t.nw();
  t.mul(a,f,f,1);
  int q=a;
  // F^p by squaring for p = 3, 7, 15, 31 or by a chain otherwise
  if (p==3) {
    o=t.nw();
    t.mul(o,a,f,c);
    return;
  }
  int b=t.nw();
  t.mul(b,a,a,1);
  if (p==5) {
    o=t.nw();
    t.mul(o,b,f,c);
    return;
  }
  int e=t.nw();
  t.mul(e,b,a,1);
  if (p==7) {
    o=t.nw();
    t.mul(o,e,f,c);
    return;
  }
  int g=t.nw();
  t.mul(g,b,b,1);
  if (p==9) {
    o=t.nw();
    t.mul(o,g,f,c);
    return;
  }
  (void)q;
  int u=t.nw();
  t.mul(u,g,e,1);
  o=t.nw();
  t.mul(o,u,f,c);
  /* p=15 */
}
// objective log(P(x1)/P(0)); returns 1e9 on runaway. Series start (stable: bounded inverse operators), then Lawson RK4 in log x
double eval(const V&a,const Ops&L,double x1,V*grad,double*xmin=0,double*Pr=0,double*Pmn=0) {
  static Tape t;
  t.clear();
  int a0=t.nw();
  for (int i=0;i<n;i++)
    t.val[i]=a[i];
  int F=t.nw();
  t.lin(F,a0,L.P.data(),1);
  int F00=F;
  V g;
  Pow q(t);
  q.f.push_back(F);
  vector<int> G_;
  gser(0,g);
  int KS=min(K,10);
  for (int k=0;k<KS;k++) {
    int r=t.nw();
    for (int i=0;i<=k;i++) {
      int c=q.coef(p,k-i);
      if (g[i]!=0)
        t.add(r,c,g[i]);
    }
    int gk=t.nw();
    t.lin(gk,r,L.inv[k].data(),1);
    G_.push_back(gk);
    int fk=t.nw();
    t.add(fk,gk,1.0/(k+1));
    q.f.push_back(fk);
  }
  int G=t.nw(),Fn=t.nw();
  double c=1;
  for (int k=0;k<=KS;k++) {
    t.add(Fn,q.f[k],c);
    if (k<KS)
      t.add(G,G_[k],c);
    c*=X0;
  }
  F=Fn;
  double lam=log(X0),h=(log(x1)-lam)/NST;
  static Exp E;
  E.build(L,h);
  const double*M=E.E1.data();
  double P0=0,Pm=0,Pmin=1e300;
  auto PP=[&](int o) {
    double s=0;
    for (int i=0;i<n;i++) {
      double v=t.val[o*n+i];
      s+=pow(v*v,(p+1)/2);
    }
    return s;
  };
  P0=PP(F00);
  for (int s=0;s<NST;s++) {
    double x=exp(lam),xm=exp(lam+h/2),xp=exp(lam+h);
    int k1,k2,k3,k4;
    npow(t,F,k1,gfun(x));
    int A=t.nw(),B=t.nw();
    t.lin(A,G,M,1);
    t.lin(B,k1,M,1);
    int F2=t.nw(),G2=t.nw();
    t.add(F2,F,1);
    t.add(F2,G,h/2*x);
    t.add(G2,A,1);
    t.add(G2,B,h/2);
    npow(t,F2,k2,gfun(xm));
    int F3=t.nw(),G3=t.nw();
    t.add(F3,F,1);
    t.add(F3,G2,h/2*xm);
    t.add(G3,A,1);
    t.add(G3,k2,h/2);
    npow(t,F3,k3,gfun(xm));
    int F4=t.nw(),w=t.nw(),G4=t.nw();
    t.add(F4,F,1);
    t.add(F4,G3,h*xm);
    t.add(w,A,1);
    t.add(w,k3,h);
    t.lin(G4,w,M,1);
    npow(t,F4,k4,gfun(xp));
    int Fe=t.nw(),Ge=t.nw(),v=t.nw();
    t.add(Fe,F,1);
    t.add(Fe,G,h/6*x);
    t.add(Fe,G2,h/3*xm);
    t.add(Fe,G3,h/3*xm);
    t.add(Fe,G4,h/6*xp);
    t.add(v,A,1);
    t.add(v,B,h/6);
    t.add(v,k2,h/3);
    t.add(v,k3,h/3);
    t.lin(Ge,v,M,1);
    t.lin(Ge,k4,L.P.data(),h/6);
    F=Fe;
    G=Ge;
    lam+=h;
    double Pc=PP(F);
    if (!(Pc<1e8*P0)||!isfinite(Pc))
      return 1e9;
    Pm=max(Pm,Pc);
    if (Pc<Pmin) {
      Pmin=Pc;
      if (xmin)
        *xmin=exp(lam);
    }
  }
  lastF.assign(&t.val[F*n],&t.val[F*n]+n);
  double P1=PP(F),r=log(P1/P0);
  if (Pr)
    *Pr=max(Pm,P0)/P0;
  if (Pmn)
    *Pmn=log(Pmin/P0);
  if (grad) {
    t.adj.assign(t.val.size(),0.0);
    for (int i=0;i<n;i++) {
      double u=t.val[F*n+i],u0=t.val[F00*n+i];
      t.adj[F*n+i]+=(p+1)*pow(u*u,(p-1)/2)*u/P1;
      t.adj[F00*n+i]-=(p+1)*pow(u0*u0,(p-1)/2)*u0/P0;
    }
    t.back();
    grad->assign(t.adj.begin(),t.adj.begin()+n);
  }
  return r;
}
static double seriesRadius(const V&a,const Ops&L) {
  Tape t;
  int a0=t.nw();
  for (int i=0;i<n;i++)
    t.val[i]=a[i];
  int F=t.nw();
  t.lin(F,a0,L.P.data(),1);
  V g;
  Pow q(t);
  q.f.push_back(F);
  gser(0,g);
  for (int k=0;k<10;k++) {
    int r=t.nw();
    for (int i=0;i<=k;i++) {
      int c=q.coef(p,k-i);
      if (g[i]!=0)
        t.add(r,c,g[i]);
    }
    int gk=t.nw();
    t.lin(gk,r,L.inv[k].data(),1);
    int fk=t.nw();
    t.add(fk,gk,1.0/(k+1));
    q.f.push_back(fk);
  }
  return min(pow(sup(t.val,q.f[10])/sup(t.val,F),-.1),pow(sup(t.val,q.f[9])/sup(t.val,F),-1./9));
}
