#include <array>
#include "axisymmetric_flow.hpp"
// exact solution: u = f(gam (s - be z)), s = t - T, f'' = -f^7 (boosted homogeneous oscillation)
int main() {
  for (auto pr:vector<array<int,2>>{{24,6},{32,10},{40,14}}) {
    int n=pr[0],L=pr[1];
    Axi f(n,L);
    double be=.4,gam=1/sqrt(1-be*be),A=1.5;
    auto F=[&](double y) {
      double a=A,b=.3;
      int k=(int)ceil(fabs(y)*600)+1;
      double h=y/k;
      for (int i=0;i<k;i++) {
        auto g=[](double q) {
          double s=q*q;
          return -q*s*s*s;
        };
        double k1a=b,k1b=g(a),k2a=b+.5*h*k1b,k2b=g(a+.5*h*k1a),k3a=b+.5*h*k2b,k3b=g(a+.5*h*k2a),k4a=b+h*k3b,k4b=g(a+h*k3a);
        a+=h/6*(k1a+2*k2a+2*k3a+k4a);
        b+=h/6*(k1b+2*k2b+2*k3b+k4b);
      }
      return a;
    };
    auto coef=[&](double tau) {
      double Vv=exp(-tau);
      int K=f.ls.size();
      V c(f.N,0.);
      V g((size_t)f.nq*f.nm);
      for (int i=0;i<f.nq;i++)
        for (int j=0;j<f.nm;j++) {
          double s=-Vv*(1+f.xq[i])/2,z=Vv*(1-f.xq[i])/2*f.mu[j];
          g[(size_t)i*f.nm+j]=pow(Vv,1./3)*F(gam*(s-be*z));
        }
      // project uh onto (1-x)^l phi Y_l to get v_l, then M_l = L v_l
      for (int k=0;k<K;k++) {
        int m=f.dim[k];
        V v(m,0.);
        for (int a=0;a<m;a++)
          for (int i=0;i<f.nq;i++) {
            double s=0;
            for (int j=0;j<f.nm;j++)
              s+=f.wm[j]*g[(size_t)i*f.nm+j]*f.Y(k,j);
            v[a]+=f.wq[i]*s*f.phi[k](i,a);
          }
        Mat A=f.Li[k],b(m,1);
        for (int a=0;a<m;a++)
          b(a,0)=v[a];
        solve(A,b);
        for (int a=0;a<m;a++)
          c[f.off[k]+a]=b(a,0);
      }
      return c;
    };
    V c0=coef(0),c1=coef(1.2),o;
    for (double cfl:{.2,.1}) {
      ARun R(f,1.2,cfl);
      R.fwd(c0,o,false);
      double e=0,q=0;
      for (int i=0;i<f.N;i++) {
        e+=pow(o[i]-c1[i],2);
        q+=c1[i]*c1[i];
      }
      printf("n=%d L=%d cfl=%.2f: relative error against the boosted exact solution %.2e (max|uh| %.3f)\n",n,L,cfl,sqrt(e/q),R.umx);
    }
  }
  // gradient check
  Axi f(24,4);
  ARun R(f,1.,.2);
  mt19937_64 g(1);
  normal_distribution<double>Nn;
  V c(f.N),l(f.N),o,gr;
  for (size_t k=0;k<f.ls.size();k++)
    for (int a=0;a<f.dim[k];a++)
      c[f.off[k]+a]=Nn(g)*pow(.6,a+f.ls[k]);
  double s=1.8/f.umax(c);
  for (auto&v:c)
    v*=s;
  for (auto&v:l)
    v=Nn(g);
  R.fwd(c,o,true);
  R.bwd(l,gr);
  for (int i:{0,5,f.off[2]+1,f.off[4]+2}) {
    double e=1e-5;
    V a=c,b=c,x,y;
    a[i]+=e;
    b[i]-=e;
    R.fwd(a,x,false);
    R.fwd(b,y,false);
    double t=0;
    for (int k=0;k<f.N;k++)
      t+=l[k]*(x[k]-y[k])/(2*e);
    R.fwd(c,o,true);
    printf("adjoint %.8f difference %.8f\n",gr[i],t);
  }
}
