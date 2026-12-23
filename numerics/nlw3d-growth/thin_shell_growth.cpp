// Largest growth |w_X(1,N)| over ALL data with |w_X(X,0)| <= 1 (projected gradient ascent from random starts).
// Thin-shell blowup in d = 3 needs growth at least of order N^(2/((p-1)(p-2))), that is N^(1/15) for p = 7.
//   thin_shell_growth N gridpoints cfl seconds seed [file for the best data]
#include "thin_shell_flow.hpp"
int main(int ac,char**av) {
  if (getenv("PWR"))
    PW=atoi(getenv("PWR"));
  double N=atof(av[1]);
  int n=atoi(av[2]);
  double cfl=atof(av[3]),sec=atof(av[4]);
  int seed=atoi(av[5]);
  S1 f(n,N,cfl);
  mt19937_64 g(seed);
  normal_distribution<double>G;
  uniform_real_distribution<double>U;
  double t0=now();
  struct B {
    double J;
    V m;
  };
  vector<B>best;
  int ns=0;
  while (now()-t0<sec) {
    V m(n+1);
    int K=1+(int)(12*U(g));
    vector<double>c(K),ph(K);
    double rho=.4+.6*U(g);
    for (int k=0;k<K;k++) {
      c[k]=G(g)*pow(rho,k);
      ph[k]=2*M_PI*U(g);
    }
    double st=pow(10.,-2*U(g));
    for (int i=0;i<=n;i++) {
      double z=log((1-f.X[i])/st+1)/log(1/st+1),s=0;
      for (int k=0;k<K;k++)
        s+=c[k]*cos(M_PI*k*z+ph[k]);
      m[i]=max(-1.,min(1.,2*s));
    }
    if (U(g)<.5)
      for (auto&v:m)
        v=-fabs(v);
    m[n]=1;
    ns++;
    V Kk,m1(n+1);
    double J=f.fwd(m,true);
    if (!isfinite(J))
      continue;
    double st1=1;
    for (int it=0;it<400&&now()-t0<sec;it++) {
      f.adj(Kk);
      double mx=0;
      for (int i=0;i<n;i++)
        mx=max(mx,fabs(Kk[i]));
      bool ok=false;
      double J1=0;
      for (int ls=0;ls<10;ls++) {
        for (int i=0;i<n;i++)
          m1[i]=max(-1.,min(1.,m[i]+st1*Kk[i]/mx));
        m1[n]=1;
        J1=f.fwd(m1,false);
        if (isfinite(J1)&&J1>J+1e-6) {
          ok=true;
          break;
        }
        st1/=3;
      }
      if (!ok)
        break;
      m=m1;
      double Jo=J;
      J=f.fwd(m,true);
      st1=min(20.,st1*2.5);
      if (J-Jo<1e-5*J)
        break;
    }
    best.push_back({J,m});
  }
  sort(best.begin(),best.end(),[](const B&a,const B&b){return a.J>b.J;});
  if (best.empty()) {
    printf("none\n");
    return 0;
  }
  V m=best[0].m;
  S1 F(2*n,N,cfl/3);
  V M(2*n+1);
  for (int i=0;i<=2*n;i++) {
    double x=F.X[i];
    int j=lower_bound(f.X.begin(),f.X.end(),x)-f.X.begin();
    if (j<=0)
      M[i]=m[0];
    else if (j>n)
      M[i]=m[n];
    else {
      double t=(x-f.X[j-1])/(f.X[j]-f.X[j-1]);
      M[i]=(1-t)*m[j-1]+t*m[j];
    }
  }
  double Jf=F.fwd(M,false);
  int zc=0;
  double e=0;
  for (int i=1;i<=n;i++) {
    if (m[i]*m[i-1]<0)
      zc++;
    e+=.5*f.h[i]*(m[i]*m[i]+m[i-1]*m[i-1]);
  }
  printf("N=%.0e n=%d: %d starts; best growth %.3f (finer grid and step %.3f), next",N,n,ns,best[0].J,Jf);
  for (int i=1;i<6&&i<(int)best.size();i++)
    printf(" %.3f",best[i].J);
  printf("; sign changes %d; energy of data %.2f; p=%d N^need %.3f\n",zc,e,PW,pow(N,2./((PW-1)*(PW-2))));
  if (ac>6) {
    FILE*o=fopen(av[6],"w");
    for (int i=0;i<=n;i++)
      fprintf(o,"%.10g %.10g\n",f.X[i],m[i]);
    fclose(o);
  }
}
