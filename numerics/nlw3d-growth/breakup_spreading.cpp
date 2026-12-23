// 1D: w_tt - w_xx + w^p = 0 on a long periodic interval. The oscillation is exactly homogeneous except for a perturbation supported in |x| < R0.
// Measures how fast the broken-up region spreads into the clean oscillation: positions where the local deviation from the homogeneous solution
// exceeds several thresholds, and the local value of theta = <w^{p+1}>/(<w_t^2>+<w_x^2>) in bins.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std;
int main(int c,char**v) {
  int p=atoi(v[1]);
  double L=atof(v[2]);
  int n=atoi(v[3]);
  double Tm=atof(v[4]),amp=atof(v[5]),R0=atof(v[6]);
  int seed=atoi(v[7]);
  double dx=L/n,dt=.4*dx;
  mt19937 g(seed);
  normal_distribution<double>N;
  vector<double>w(n,1.0),q(n,0.0),a(n);
  int M=40;
  for (int m=1;m<=M;m++) {
    double k=4.0*m/M,A=amp*N(g)/sqrt(M),B=amp*N(g)/sqrt(M);
    for (int i=0;i<n;i++) {
      double x=(i-n/2)*dx;
      if (fabs(x)<R0) {
        double b=pow(cos(M_PI*x/(2*R0)),4);
        w[i]+=b*(A*cos(k*x)+B*sin(k*x));
      }
    }
  }
  auto acc=[&]() {
    double c2=1/(dx*dx*12);
#pragma omp simd
    for (int i=2;i<n-2;i++) {
      double u=w[i],s=u*u;
      a[i]=(-w[i-2]+16*w[i-1]-30*u+16*w[i+1]-w[i+2])*c2-(p==7?s*s*s*u:p==5?s*s*u:s*u);
    }
    for (int i:{0,1,n-2,n-1}) {
      double u=w[i],s=u*u;
      a[i]=-(p==7?s*s*s*u:p==5?s*s*u:s*u);
    }
  };
  acc();
  long st=(long)(Tm/dt);
  int nb=10;
  long ns=st/nb;
  double per=p==7?9.3:p==5?8.4:7.4163;
  int B=(int)(15/dx),nB=n/B;
  vector<double>P(nB,0.),K(nB,0.),X(nB,0.),D(nB,0.);
  for (long s=1;s<=st;s++) {
    for (int i=0;i<n;i++)
      q[i]+=dt/2*a[i];
    for (int i=0;i<n;i++)
      w[i]+=dt*q[i];
    acc();
    for (int i=0;i<n;i++)
      q[i]+=dt/2*a[i];
    bool rec=(s%ns)>ns*0.75;
    if (rec&&s%16==0) {
      for (int b=0;b<nB;b++) {
        double sp=0,sk=0,sx=0,md=0;
        for (int i=b*B+1;i<(b+1)*B;i++) {
          double u2=w[i]*w[i],d=(w[i]-w[i-1])/dx;
          sp+=u2*u2*(p>=5?u2:1)*(p>=7?u2:1);
          sk+=q[i]*q[i];
          sx+=d*d;
          md=max(md,fabs(w[i]-w[0]));
        }
        P[b]+=sp;
        K[b]+=sk;
        X[b]+=sx;
        D[b]=max(D[b],md);
      }
    }
    if (s%ns==0) {
      double t=s*dt;
      const double ce[]={0,.2,.4,.6,.667,.75,.85,.95};
      printf("t=%6.0f (%3.0f osc.) theta on x/t in",t,t/per);
      for (int z=0;z<7;z++) {
        double sp=0,sk=0;
        for (int b=0;b<nB;b++) {
          double y=fabs(((b+.5)*B-n/2)*dx)/(t*.875);
          if (y>=ce[z]&&y<ce[z+1]) {
            sp+=P[b];
            sk+=K[b]+X[b];
          }
        }
        if (sk>0)
          printf("  [%.2f,%.2f] %.3f",ce[z],ce[z+1],sp/sk);
        else
          printf("  [%.2f,%.2f]   -  ",ce[z],ce[z+1]);
      }
      double far=0;
      for (int b=0;b<nB;b++)
        if (fabs(((b+.5)*B-n/2)*dx)>1.1*t+60)
          far=max(far,D[b]);
      printf("  | clean region deviates by %.0e\n",far);
      fflush(stdout);
      fill(P.begin(),P.end(),0.);
      fill(K.begin(),K.end(),0.);
      fill(X.begin(),X.end(),0.);
      fill(D.begin(),D.end(),0.);
    }
  }
}
