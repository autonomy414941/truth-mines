#include "radial_flow.hpp"
#include <sstream>
#include <fstream>
// radial_recheck file [dn cfl Tmax]: re-evaluates stored optima at n and n + dn modes; prints |m(T)|_12 / |m(0)|_12 * exp(T/3) for T = 1..Tmax,
// max |u| on the path and the relative size of the last coefficients (resolution).
int main(int ac,char**av) {
  ifstream g(av[1]);
  int dn=ac>2?atoi(av[2]):30;
  double cfl=ac>3?atof(av[3]):.08;
  int Tm=ac>4?atoi(av[4]):6;
  string l;
  while (getline(g,l)) {
    stringstream s(l);
    double d,T;
    int p,n;
    s>>d>>p>>n>>T;
    V c(n);
    for (auto&v:c)
      s>>v;
    for (int r=0;r<2;r++) {
      int n2=n+(r?dn:0);
      double cf=r?cfl:.2;
      Flow f(d,p,n2,0,.1);
      Mat P(f.nq,n2);
      {
        V a(n2),b(n2);
        for (int i=0;i<f.nq;i++) {
          legendre(n2,f.xq[i],a.data(),b.data());
          for (int k=0;k<n2;k++)
            P(i,k)=a[k];
        }
      }
      auto lq=[&](const Mat&M) {
        double mx=0,q=0;
        V v(f.nq);
        for (int i=0;i<f.nq;i++) {
          double t=0;
          for (int k=0;k<n2;k++)
            t+=P(i,k)*M(k,0);
          v[i]=t;
          mx=max(mx,fabs(t));
        }
        for (int i=0;i<f.nq;i++)
          q+=f.wq[i]*pow(fabs(v[i])/mx,12);
        return mx*pow(q,1./12);
      };
      Mat M(n2,1);
      V y(n2,0.);
      for (int k=0;k<n;k++)
        y[k]=M(k,0)=c[k];
      double u0=f.umax(y),L0=lq(M),um=u0,tail=0;
      printf("%s T=%.0f n=%d cfl=%.2f |u0|=%.3f ratio:",r?"  ":"",T,n2,cf,u0);
      bool ok=true;
      for (int t=1;t<=Tm&&ok;t++) {
        for (int q=0;q<20&&ok;q++) {
          V z(n2);
          for (int k=0;k<n2;k++)
            z[k]=M(k,0);
          double u=f.umax(z);
          if (!isfinite(u)||u>30) {
            ok=false;
            break;
          }
          um=max(um,u);
          double h=.05;
          f.run(M,h,(int)ceil(h*max(1.,pow(u*1.1,3.))/cf)+2);
          double b=0,a=0;
          for (int k=0;k<n2;k++) {
            b=max(b,fabs(M(k,0)));
            if (k>=n2-3)
              a=max(a,fabs(M(k,0)));
          }
          tail=max(tail,a/b);
        }
        if (ok)
          printf(" %.3f",lq(M)/L0*exp(t/3.));
      }
      printf("%s | max|u| %.2f tail %.1e\n",ok?"":" LOST",um,tail);
      fflush(stdout);
    }
  }
}
