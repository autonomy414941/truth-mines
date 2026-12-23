// Residual and Jacobian of the two-sided shooting problem for use from Python (ctypes).
#include "two_sided_shooting.hpp"
static bool res(const double*z,int J,int H,int n,double s,double cw,double*r) {
  static thread_local Prob P;
  static thread_local int h0=-1,n0=-1;
  P.J=J;
  P.H=H;
  P.n=n;
  if (h0!=H||n0!=n) {
    P.init();
    h0=H;
    n0=n;
  }
  P.s=s;
  P.cw=cw;
  double T=exp(z[4*J]);
  P.kap=z[4*J+1];
  V a(z,z+2*J),m(z+2*J,z+4*J),F,G,F2,G2;
  if (!(T>1e-3&&T<200)||!P.inward(a,T,P.xm,F,G)||!P.outward(m,T,1-P.xm,F2,G2))
    return false;
  int N=2*H;
  double w=2*M_PI/T;
  for (int i=0;i<N;i++) {
    r[i]=F[i]-F2[i];
    r[N+i]=(G[i]-G2[i])/(1+w*(i/2*2+1));
  }
  r[2*N]=z[2*J+1];
  return true;
}
extern "C" int residual(const double*z,int J,int H,int n,double s,double cw,double*r) {
  return res(z,J,H,n,s,cw,r);
}
extern "C" int jacobian(const double*z,int J,int H,int n,double s,double cw,double e,double*A) {
  int m=4*J+2,N=4*H+1,bad=0;
#pragma omp parallel for schedule(dynamic) reduction(+:bad)
  for (int j=0;j<m;j++) {
    V a(z,z+m),b(z,z+m),ra(N),rb(N);
    a[j]+=e;
    b[j]-=e;
    if (!res(a.data(),J,H,n,s,cw,ra.data())||!res(b.data(),J,H,n,s,cw,rb.data())) {
      bad++;
      continue;
    }
    for (int i=0;i<N;i++)
      A[i*m+j]=(ra[i]-rb[i])/(2*e);
  }
  return bad==0;
}
