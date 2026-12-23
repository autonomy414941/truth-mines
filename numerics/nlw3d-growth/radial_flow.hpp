// Self-similar flow of u_tt - Lap u + u^p = 0 (radial, dimension d) in Legendre coefficients of m = (1-x)u_x - kap u, and
// Levenberg-Marquardt for half-period antiperiodic orbits Phi_h(c) = -c.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <chrono>
#include <complex>
using namespace std;
typedef vector<double> V;
static double now() {
  return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();
}
struct Mat {
  int r,c;
  V a;
  Mat(int r=0,int c=0):r(r),c(c),a((size_t)r*c,0.) {
  }
  double&operator()(int i,int j) {
    return a[(size_t)i*c+j];
  }
  double operator()(int i,int j)const {
    return a[(size_t)i*c+j];
  }
};
static void mul(const Mat&A,const Mat&B,Mat&C) {
  if (C.r!=A.r||C.c!=B.c)
    C=Mat(A.r,B.c);
  int m=B.c;
  fill(C.a.begin(),C.a.end(),0.);
  for (int i=0;i<A.r;i++) {
    double*__restrict o=&C.a[(size_t)i*m];
    for (int k=0;k<A.c;k++) {
      double t=A(i,k);
      if (t==0)
        continue;
      const double*__restrict b=&B.a[(size_t)k*m];
      for (int j=0;j<m;j++)
        o[j]+=t*b[j];
    }
  }
}
static Mat operator*(const Mat&A,const Mat&B) {
  Mat C;
  mul(A,B,C);
  return C;
}
static Mat eye(int n) {
  Mat I(n,n);
  for (int i=0;i<n;i++)
    I(i,i)=1;
  return I;
}
static bool solve(Mat A,Mat&B) {
  int n=A.r,m=B.c;
  for (int k=0;k<n;k++) {
    int p=k;
    for (int i=k+1;i<n;i++)
      if (fabs(A(i,k))>fabs(A(p,k)))
        p=i;
    if (!(fabs(A(p,k))>1e-300))
      return false;
    if (p!=k) {
      for (int j=0;j<n;j++)
        swap(A(p,j),A(k,j));
      for (int j=0;j<m;j++)
        swap(B(p,j),B(k,j));
    }
    for (int i=k+1;i<n;i++) {
      double t=A(i,k)/A(k,k);
      if (t==0)
        continue;
      for (int j=k;j<n;j++)
        A(i,j)-=t*A(k,j);
      for (int j=0;j<m;j++)
        B(i,j)-=t*B(k,j);
    }
  }
  for (int k=n-1;k>=0;k--) {
    for (int j=0;j<m;j++) {
      double t=B(k,j);
      for (int i=k+1;i<n;i++)
        t-=A(k,i)*B(i,j);
      B(k,j)=t/A(k,k);
    }
  }
  return true;
}
static Mat expmT(const Mat&L,double t) {
  int n=L.r;
  double nm=0;
  for (int i=0;i<n;i++) {
    double s=0;
    for (int j=0;j<n;j++)
      s+=fabs(L(i,j));
    nm=max(nm,s);
  }
  nm*=fabs(t);
  int q=0;
  while (nm>.5) {
    nm/=2;
    q++;
  }
  double f=t/pow(2.,q);
  Mat A=L;
  for (auto&v:A.a)
    v*=f;
  Mat E=eye(n),T=eye(n);
  for (int k=1;k<=11;k++) {
    T=T*A;
    for (auto&v:T.a)
      v/=k;
    for (size_t i=0;i<E.a.size();i++)
      E.a[i]+=T.a[i];
  }
  for (int i=0;i<q;i++)
    E=E*E;
  return E;
}
static void legendre(int n,double x,double*P,double*dP) {
  double t=2*x-1;
  P[0]=1;
  if (n>1)
    P[1]=t;
  for (int k=2;k<n;k++)
    P[k]=((2*k-1)*t*P[k-1]-(k-1)*P[k-2])/k;
  dP[0]=0;
  for (int k=1;k<n;k++) {
    dP[k]=(k>=2?dP[k-2]:0.)+(2*k-1)*P[k-1];
  }
  for (int k=0;k<n;k++) {
    double s=sqrt(2.*k+1);
    P[k]*=s;
    dP[k]*=2*s;
  }
}
static void gauss(int n,V&x,V&w) {
  x.resize(n);
  w.resize(n);
  for (int i=0;i<n;i++) {
    double z=cos(M_PI*(i+.75)/(n+.5)),pp=0;
    for (int it=0;it<60;it++) {
      double p0=1,p1=z;
      for (int k=2;k<=n;k++) {
        double p2=((2*k-1)*z*p1-(k-1)*p0)/k;
        p0=p1;
        p1=p2;
      }
      pp=n*(z*p1-p0)/(z*z-1);
      double dz=p1/pp;
      z-=dz;
      if (fabs(dz)<1e-15)
        break;
    }
    x[i]=(1-z)/2;
    w[i]=1/((1-z*z)*pp*pp);
  }
}
struct Flow {
  int n,nq;
  double d;
  int p;
  double al,kap,a;
  V xq,wq;
  Mat Lin,Li,U,W,R,Ri;
  int j;
  // Li: coefficients of m -> coefficients of u;  U: coefficients of m -> values of u at quadrature nodes; W: projection of (1-x)u^p/4
  // j < 0: smallest j with a + j > 1 (the linear flow contracts in H^j)
  Flow(double d,int p,int n,int jj=-1,double sc=.1):n(n),d(d),p(p) {
    al=2./(p-1);
    kap=(d-1)/2;
    a=1+al-kap;
    nq=2*n+6;
    gauss(nq,xq,wq);
    Mat P(nq,n),D(nq,n);
    V t(n),dt(n);
    for (int i=0;i<nq;i++) {
      legendre(n,xq[i],t.data(),dt.data());
      for (int k=0;k<n;k++) {
        P(i,k)=t[k];
        D(i,k)=dt[k];
      }
    }
    Mat L(n,n),XD(n,n);
    for (int j=0;j<n;j++)
      for (int k=0;k<n;k++) {
        double s1=0,s2=0;
        for (int i=0;i<nq;i++) {
          s1+=wq[i]*P(i,j)*(1-xq[i])*D(i,k);
          s2+=wq[i]*P(i,j)*xq[i]*D(i,k);
        }
        L(j,k)=s1-(j==k?kap:0);
        XD(j,k)=s2;
      }
    Li=eye(n);
    solve(L,Li);
    Mat K=XD;
    for (int i=0;i<n;i++)
      K(i,i)+=kap;
    Mat KL=K*Li;
    Lin=Mat(n,n);
    for (int i=0;i<n;i++)
      for (int j=0;j<n;j++)
        Lin(i,j)=-(XD(i,j)+(i==j?a:0))+(kap-1)*KL(i,j);
    U=P*Li;
    W=Mat(n,nq);
    for (int k=0;k<n;k++)
      for (int i=0;i<nq;i++)
        W(k,i)=.25*wq[i]*(1-xq[i])*P(i,k);
    j=jj;
    if (j<0) {
      j=0;
      while (a+j<=1)
        j++;
    }
    Mat DL(n,n);
    for (int r=0;r<n;r++)
      for (int k=0;k<n;k++) {
        double q=0;
        for (int i=0;i<nq;i++)
          q+=wq[i]*P(i,r)*D(i,k);
        DL(r,k)=q;
      }
    Mat G=eye(n),Q=eye(n);
    double w=1;
    for (int q=1;q<=j;q++) {
      Q=DL*Q;
      w*=sc*sc;
      for (int r=0;r<n;r++)
        for (int k=0;k<n;k++) {
          double t=0;
          for (int i=0;i<n;i++)
            t+=Q(i,r)*Q(i,k);
          G(r,k)+=w*t;
        }
    }
    R=Mat(n,n);
    for (int r=0;r<n;r++)
      for (int k=r;k<n;k++) {
        double t=G(r,k);
        for (int i=0;i<r;i++)
          t-=R(i,r)*R(i,k);
        R(r,k)=(k==r)?sqrt(t):t/R(r,r);
      }
    Ri=eye(n);
    solve(R,Ri);
    Lin=R*(Lin*Ri);
    U=U*Ri;
    W=R*W;
  }
  V toC(const V&y)const {
    V c(n,0.);
    for (int i=0;i<n;i++)
      for (int k=0;k<n;k++)
        c[i]+=Ri(i,k)*y[k];
    return c;
  }
  V toY(const V&c)const {
    V y(n,0.);
    for (int i=0;i<n;i++)
      for (int k=0;k<n;k++)
        y[i]+=R(i,k)*c[k];
    return y;
  }
  double umax(const V&c)const {
    double m=0;
    for (int i=0;i<nq;i++) {
      double s=0;
      for (int k=0;k<n;k++)
        s+=U(i,k)*c[k];
      m=max(m,fabs(s));
    }
    return m;
  }
  mutable Mat T1;
  mutable bool tang=false;
  void nl(const Mat&M,Mat&O)const {
    mul(U,M,T1);
    if (tang) {
      int m=M.c;
      for (int i=0;i<nq;i++) {
        double*q=&T1.a[(size_t)i*m];
        double u=q[0],u2=u*u,r=1;
        for (int k=0;k<(p-1)/2;k++)
          r*=u2;
        double fc=p*r;
        q[0]=r*u;
        for (int k=1;k<m;k++)
          q[k]*=fc;
      }
      mul(W,T1,O);
      return;
    }
    if (p==7)
      for (auto&v:T1.a) {
        double q=v*v;
        v=v*q*q*q;
      } else
        for (auto&v:T1.a) {
          double q=v*v,r=v;
          for (int k=0;k<(p-1)/2;k++)
            r*=q;
          v=r;
        }
    mul(W,T1,O);
  }
  int steps(const V&c,double h,double cfl)const {
    double um=min(umax(c),14.);
    return (int)ceil(h*max(1.,pow(um,(p-1)/2.))/cfl)+3;
  }
  void run(Mat&M,double h,int ns)const {
    double dt=h/ns;
    Mat E1=expmT(Lin,dt/2),E2=E1*E1,k1,k2,k3,k4,em,ek,t,s;
    size_t z=M.a.size();
    for (int q=0;q<ns;q++) {
      nl(M,k1);
      mul(E1,M,em);
      mul(E1,k1,ek);
      t=em;
      for (size_t i=0;i<z;i++)
        t.a[i]+=.5*dt*ek.a[i];
      nl(t,k2);
      t=em;
      for (size_t i=0;i<z;i++)
        t.a[i]+=.5*dt*k2.a[i];
      nl(t,k3);
      t=em;
      for (size_t i=0;i<z;i++)
        t.a[i]+=dt*k3.a[i];
      mul(E1,t,s);
      nl(s,k4);
      t=em;
      for (size_t i=0;i<z;i++)
        t.a[i]+=dt/6*ek.a[i]+dt/3*(k2.a[i]+k3.a[i]);
      mul(E1,t,M);
      for (size_t i=0;i<z;i++)
        M.a[i]+=dt/6*k4.a[i];
    }
  }
};
static double nrm(const V&c) {
  double s=0;
  for (double v:c)
    s+=v*v;
  return sqrt(s);
}
struct LM {
  Flow&f;
  int n,nc;
  double cfl;
  double sgn;
  double ulim=4.;
  int slowmax=5;
  LM(Flow&f,double cfl=.35,double sgn=1):f(f),n(f.n),nc(f.n),cfl(cfl),sgn(sgn) {
  }
  bool res(const V&c,double h,V&r,int ns=0) {
    Mat M(n,1);
    for (int i=0;i<n;i++)
      M(i,0)=c[i];
    f.run(M,h,ns?ns:f.steps(c,h,cfl));
    double q=nrm(c);
    r.resize(n);
    for (int i=0;i<n;i++) {
      r[i]=(M(i,0)+sgn*c[i])/q;
      if (!isfinite(r[i]))
        return false;
    }
    return true;
  }
  bool jac(const V&c,double h,V&r,Mat&J) {
    double q=nrm(c);
    Mat M(n,n+1);
    for (int i=0;i<n;i++) {
      M(i,0)=c[i];
      M(i,i+1)=1;
    }
    int ns=f.steps(c,h,cfl);
    f.tang=true;
    f.run(M,h,ns);
    f.tang=false;
    r.resize(n);
    for (int i=0;i<n;i++) {
      r[i]=(M(i,0)+sgn*c[i])/q;
      if (!isfinite(r[i]))
        return false;
    }
    J=Mat(n,n+1);
    for (int i=0;i<n;i++)
      for (int j=0;j<n;j++)
        J(i,j)=(M(i,j+1)+(i==j?sgn:0))/q-r[i]*c[j]/(q*q);
    Mat e(n,1),k;
    for (int i=0;i<n;i++)
      e(i,0)=M(i,0);
    f.nl(e,k);
    Mat le=f.Lin*e;
    for (int i=0;i<n;i++)
      J(i,n)=(le(i,0)+k(i,0))/q;
    return true;
  }
  // least squares min |J S z + r|^2 + lam |z|^2 by Householder QR of the augmented matrix
  static bool lsq(const Mat&J,const V&S,const V&r,double lam,V&z) {
    int n=J.r,m=J.c,R=n+m;
    Mat A(m,R);
    V b(R,0.);
    double sl=sqrt(lam);
    for (int j=0;j<m;j++) {
      for (int i=0;i<n;i++)
        A(j,i)=J(i,j)*S[j];
      A(j,n+j)=sl;
    }
    for (int i=0;i<n;i++)
      b[i]=-r[i];
    for (int k=0;k<m;k++) {
      double*ak=&A(k,0);
      double s=0;
      for (int i=k;i<R;i++)
        s+=ak[i]*ak[i];
      s=sqrt(s);
      if (s==0)
        return false;
      double al=ak[k]>0?-s:s,v0=ak[k]-al,vv=v0*v0;
      for (int i=k+1;i<R;i++)
        vv+=ak[i]*ak[i];
      auto ap=[&](double*x) {
        double t=v0*x[k];
        for (int i=k+1;i<R;i++)
          t+=ak[i]*x[i];
        t*=2/vv;
        x[k]-=t*v0;
        for (int i=k+1;i<R;i++)
          x[i]-=t*ak[i];
      };
      for (int j=k+1;j<m;j++)
        ap(&A(j,0));
      ap(b.data());
      ak[k]=al;
      for (int i=k+1;i<R;i++)
        ak[i]=ak[i];
    }
    z.assign(m,0.);
    for (int k=m-1;k>=0;k--) {
      double t=b[k];
      for (int j=k+1;j<m;j++)
        t-=A(j,k)*z[j];
      z[k]=t/A(k,k);
      if (!isfinite(z[k]))
        return false;
    }
    return true;
  }
  double solveLM(V&c,double&h,double h0,double h1,int it,double tol,double amax,bool verb=false) {
    V r;
    Mat J;
    if (!jac(c,h,r,J))
      return INFINITY;
    double g=nrm(r),lam=1e-2;
    int slow=0;
    for (int k=0;k<it;k++) {
      double q=nrm(c);
      int m=n+1;
      V S(m,q);
      S[n]=h;
      bool ok=false;
      V c1(n),r1;
      double hh=h,g1=0;
      for (int t=0;t<9;t++) {
        V b;
        if (lsq(J,S,r,lam,b)) {
          double mx=0;
          for (auto v:b)
            mx=max(mx,fabs(v));
          double sc=min(1.,.5/mx);
          for (int i=0;i<n;i++)
            c1[i]=c[i]+sc*b[i]*q;
          hh=h*(1+sc*b[n]);
          if (hh>h0&&hh<h1&&nrm(c1)<amax&&f.umax(c1)<ulim&&res(c1,hh,r1)) {
            g1=nrm(r1);
            if (g1<g) {
              ok=true;
              break;
            }
          }
        }
        lam*=7;
      }
      if (!ok)
        break;
      if (g1>.93*g&&g1>1e-5)
        slow++;
      else
        slow=0;
      c=c1;
      h=hh;
      lam=max(lam/10,1e-20);
      if (!jac(c,h,r,J))
        return INFINITY;
      g=nrm(r);
      if (verb)
        printf("   it %d res %.3e h %.7f |c| %.5f\n",k,g,h,nrm(c));
      if (g<tol||slow>=slowmax)
        break;
    }
    return g;
  }
  double tail(const V&y) {
    V c=f.toC(y);
    double t=0,m=0;
    for (int i=0;i<n;i++) {
      m=max(m,fabs(c[i]));
      if (i>=n-3)
        t=max(t,fabs(c[i]));
    }
    return t/m;
  }
};
