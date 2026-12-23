// Real radial DSS profiles, antiperiodic in tau, by two-sided shooting.
// (x d_x + kap + d_tau) F_x = g(x) F^p on 0<=x<=1, g = c (1 - s x)^{-(p-1)}, smooth at x=0 (light cone), F(1,.)=0 (centre; s=1: F=(1-x) H, H smooth).
// Unknowns: cone data a, centre data m = -F_x(1,.), log T. Residual: jump of F and F_x at x=xm. d=3 is kap = 2/(p-1), s=1, c=2^{p-3}.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <chrono>
#include <algorithm>
#include <cstring>
using namespace std;
typedef vector<double> V;
struct Prob {
  int J=8,H=20,n=64,p=7,K=18;
  double kap=1./3,s=1,cw=1,xm=.5;
  // J: harmonics in the unknowns, H: harmonics kept in the flow (odd ones 1,3,..,2H-1), n points on half a period
  vector<double> C,S,B,BT;
  // n x H, interleaved tables
  void init() {
    C.assign(n*H,0);
    S=C;
    for (int i=0;i<n;i++)
      for (int j=0;j<H;j++) {
        double t=M_PI*i/n*(2*j+1);
        C[i*H+j]=cos(t);
        S[i*H+j]=sin(t);
      }
    B.assign(2*H*n,0);
    BT=B;
    for (int i=0;i<n;i++)
      for (int j=0;j<H;j++) {
        B[2*j*n+i]=C[i*H+j];
        B[(2*j+1)*n+i]=S[i*H+j];
      }
  }
  // spectral vectors: 2H entries (cos,sin interleaved)
  void toGrid(const double*f,double*g)const {
    for (int i=0;i<n;i++)
      g[i]=0;
    for (int j=0;j<2*H;j++) {
      const double*b=&B[j*n];
      double c=f[j];
      for (int i=0;i<n;i++)
        g[i]+=c*b[i];
    }
  }
  void toSpec(const double*g,double*f)const {
    for (int j=0;j<2*H;j++) {
      const double*b=&B[j*n];
      double s=0;
      for (int i=0;i<n;i++)
        s+=g[i]*b[i];
      f[j]=s*2.0/n;
    }
  }
  // power series of g around x0
  void gser(double x0,V&g)const {
    g.assign(K+2,0);
    double b=1-s*x0,c=cw*pow(b,-(p-1));
    for (int k=0;k<=K+1;k++) {
      g[k]=c;
      c*=(p-1+k)*s/((k+1)*b);
    }
  }
  struct PowS {
    int p,n;
    vector<vector<V>> pw;
    PowS(int p,int n):p(p),n(n),pw(p+1) {
    }
    void push(const V&f) {
      pw[1].push_back(f);
      for (int q=2;q<=p;q++) {
        if (!need(q))
          continue;
        int a=q%2?q-1:q/2,b=q-a;
        if (q==6) {
          a=4;
          b=2;
        }
        int k=pw[1].size()-1;
        V o(n,0.0);
        for (int i=0;i<=k;i++) {
          const V&x=pw[a][i],&y=pw[b][k-i];
          for (int m=0;m<n;m++)
            o[m]+=x[m]*y[m];
        }
        pw[q].push_back(o);
      }
    }
    bool need(int q)const {
      // exponents used by the chain p -> ...
      int r=p;
      vector<int> st {
        p
      };
      while (!st.empty()) {
        int u=st.back();
        st.pop_back();
        if (u==q)
          return true;
        if (u<=1)
          continue;
        int a=u%2?u-1:u/2,b=u-a;
        if (u==6) {
          a=4;
          b=2;
        }
        st.push_back(a);
        st.push_back(b);
      }
      (void)r;
      return false;
    }
  };
  bool inward(const V&a,double T,double x1,V&F,V&G,double*Pmin=0)const {
    int N=2*H;
    F.assign(N,0);
    G.assign(N,0);
    for (size_t i=0;i<a.size()&&i<(size_t)N;i++)
      F[i]=a[i];
    double x=0;
    V g;
    int st=0;
    V w(H);
    for (int j=0;j<H;j++)
      w[j]=2*M_PI*(2*j+1)/T;
    while (x<x1-1e-14) {
      if (++st>3000)
        return false;
      gser(x,g);
      PowS P(p,n);
      vector<V> fk(K+1,V(N)),gk(K+1,V(N));
      fk[0]=F;
      if (x>0)
        gk[0]=G;
      V gr(n),rr(n),rs(N);
      for (int k=0;k<K;k++) {
        toGrid(fk[k].data(),gr.data());
        P.push(gr);
        fill(rr.begin(),rr.end(),0.0);
        for (int i=0;i<=k;i++) {
          if (g[i]==0)
            continue;
          const V&q=P.pw[p][k-i];
          for (int m=0;m<n;m++)
            rr[m]+=g[i]*q[m];
        }
        toSpec(rr.data(),rs.data());
        if (x==0) {
          double l=k+kap;
          for (int j=0;j<H;j++) {
            double d=l*l+w[j]*w[j];
            double A=rs[2*j],B=rs[2*j+1];
            /* (l+d_tau)(c cos+e sin)=A cos+B sin: l c + w e = A, l e - w c = B */ gk[k][2*j]=(l*A-w[j]*B)/d;
            gk[k][2*j+1]=(l*B+w[j]*A)/d;
          }
        } else {
          double l=k+kap;
          for (int j=0;j<H;j++) {
            double c=gk[k][2*j],e=gk[k][2*j+1];
            gk[k+1][2*j]=(rs[2*j]-(l*c+w[j]*e))/(x*(k+1));
            gk[k+1][2*j+1]=(rs[2*j+1]-(l*e-w[j]*c))/(x*(k+1));
          }
        }
        for (int j=0;j<N;j++)
          fk[k+1][j]=gk[k][j]/(k+1);
      }
      auto nr=[&](const V&v) {
        double s=0;
        for (double q:v)
          s+=q*q;
        return sqrt(s)+1e-300;
      };
      double f0=nr(fk[0]);
      if (!(f0<100))
        return false;
      double R=min(pow(nr(fk[K])/f0,-1.0/K),pow(nr(fk[K-1])/f0,-1.0/(K-1)));
      double g0=nr(gk[0]);
      R=min(R,min(pow(nr(gk[K-1])/g0,-1.0/(K-1)),pow(nr(gk[K-2])/g0,-1.0/(K-2))));
      double h=min(R*.14,x1-x);
      V Fn(N,0.0),Gn(N,0.0);
      double c=1;
      for (int k=0;k<=K;k++) {
        for (int j=0;j<N;j++) {
          Fn[j]+=c*fk[k][j];
          if (k<K)
            Gn[j]+=c*gk[k][j];
        }
        c*=h;
      }
      x+=h;
      F=Fn;
      G=Gn;
      if (!isfinite(nr(F)))
        return false;
      (void)Pmin;
    }
    return true;
  }
  // from the centre: z=1-x, F=sum_{k>=1} F_k z^k, F_1=m; (1-z)F_zz-(kap+d_tau)F_z = g z^{p}... with g=cw (1-s+s z)^{-(p-1)}; only s=1 here: rhs = cw z H^p
  bool outward(const V&mm,double T,double z1,V&F,V&G)const {
    int N=2*H;
    V w(H);
    for (int j=0;j<H;j++)
      w[j]=2*M_PI*(2*j+1)/T;
    auto nr=[&](const V&v) {
      double q=0;
      for (double u:v)
        q+=u*u;
      return sqrt(q)+1e-300;
    };
    V gr(n),rs(N),rr(n);
    double z=0;
    V Fz(N,0.0);
    F.assign(N,0);
    for (size_t i=0;i<mm.size()&&i<(size_t)N;i++)
      Fz[i]=mm[i];
    if (s>=1) {
      // first step by the series at z=0 (F = z H, H smooth)
      vector<V> f(K+3,V(N,0.0));
      f[1]=Fz;
      PowS Q(p,n);
      for (int k=0;k+2<=K+1;k++) {
        V r(N,0.0);
        if (k>=1) {
          toGrid(f[k].data(),gr.data());
          Q.push(gr);
          toSpec(Q.pw[p][k-1].data(),rs.data());
          for (int j=0;j<N;j++)
            r[j]=cw*rs[j];
        }
        double l=k+kap;
        for (int j=0;j<H;j++) {
          double c=(k+1)*f[k+1][2*j],e=(k+1)*f[k+1][2*j+1];
          f[k+2][2*j]=(l*c+w[j]*e+r[2*j])/((k+1)*(k+2));
          f[k+2][2*j+1]=(l*e-w[j]*c+r[2*j+1])/((k+1)*(k+2));
        }
      }
      double f0=nr(f[1]);
      if (!(f0<1e4))
        return false;
      double R=min(pow(nr(f[K+1])/f0,-1.0/K),pow(nr(f[K])/f0,-1.0/(K-1)));
      z=min(.14*R,z1);
      fill(Fz.begin(),Fz.end(),0.0);
      double c=1;
      for (int k=0;k<=K+1;k++) {
        for (int j=0;j<N;j++) {
          F[j]+=c*f[k][j];
        }
        c*=z;
      }
      c=1;
      for (int k=1;k<=K+1;k++) {
        for (int j=0;j<N;j++)
          Fz[j]+=k*c*f[k][j];
        c*=z;
      }
    }
    int st=0;
    while (z<z1-1e-14) {
      if (++st>3000)
        return false;
      PowS Q(p,n);
      vector<V> a(K+2,V(N,0.0));
      a[0]=F;
      a[1]=Fz;
      V g(K+1);
      double b=1-s+s*z;
      double cc=cw*pow(b,-(p-1));
      for (int k=0;k<=K;k++) {
        g[k]=cc;
        cc*=-(double)(p-1+k)*s/((k+1)*b);
      }
      for (int k=0;k+2<=K+1;k++) {
        toGrid(a[k].data(),gr.data());
        Q.push(gr);
        fill(rr.begin(),rr.end(),0.0);
        for (int i=0;i<=k;i++) {
          const V&q=Q.pw[p][k-i];
          for (int m=0;m<n;m++)
            rr[m]+=g[i]*q[m];
        }
        toSpec(rr.data(),rs.data());
        double l=k+kap;
        for (int j=0;j<H;j++) {
          double c1=(k+1)*a[k+1][2*j],e1=(k+1)*a[k+1][2*j+1];
          double D=(1-z)*(k+1)*(k+2);
          a[k+2][2*j]=(l*c1+w[j]*e1+rs[2*j])/D;
          a[k+2][2*j+1]=(l*e1-w[j]*c1+rs[2*j+1])/D;
        }
      }
      double sc=max(b,1e-3);
      double q0=nr(a[0])+nr(a[1])*sc;
      if (!(q0<1e4))
        return false;
      double R2=min(pow(nr(a[K+1])/q0,-1.0/(K+1)),pow(nr(a[K])/q0,-1.0/K));
      double h=min(.14*R2,z1-z);
      if (s>0)
        h=min(h,.2*b/s);
      V Fn(N,0.0),Fd(N,0.0);
      double c2=1;
      for (int k=0;k<=K+1;k++) {
        for (int j=0;j<N;j++)
          Fn[j]+=c2*a[k][j];
        c2*=h;
      }
      c2=1;
      for (int k=1;k<=K+1;k++) {
        for (int j=0;j<N;j++)
          Fd[j]+=k*c2*a[k][j];
        c2*=h;
      }
      z+=h;
      F=Fn;
      Fz=Fd;
      if (!isfinite(nr(F)))
        return false;
    }
    G=Fz;
    for (auto&q:G)
      q=-q;
    return true;
  }
};
