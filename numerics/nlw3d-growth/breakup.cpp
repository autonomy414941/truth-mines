// 1D: w_tt - w_xx + w^p = 0, periodic, homogeneous oscillation of amplitude 1 plus a small perturbation. Measures theta = <w^{p+1}>/(<w_t^2>+<w_x^2>) (1 = one phase, 0 = free waves).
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
  double Tm=atof(v[4]),eps=atof(v[5]);
  int seed=atoi(v[6]);
  double dx=L/n,dt=.4*dx;
  mt19937 g(seed);
  normal_distribution<double>N;
  vector<double>w(n,1.0),q(n,0.0),a(n);
  // smooth random perturbation with wave numbers up to about 3 (units of the amplitude)
  int M=(int)(3*L/(2*M_PI));
  for (int m=1;m<=M;m++) {
    double A=eps*N(g)/sqrt(M),B=eps*N(g)/sqrt(M);
    for (int i=0;i<n;i++) {
      double x=2*M_PI*m*i/(double)n;
      w[i]+=A*cos(x)+B*sin(x);
    }
  }
  auto acc=[&]() {
    double c2=1/(dx*dx*12);
    for (int i=0;i<n;i++) {
      int m1=i?i-1:n-1,m2=i>1?i-2:i+n-2,p1=i+1<n?i+1:0,p2=i+2<n?i+2:i+2-n;
      double u=w[i],s=u*u,f=p==3?s*u:p==5?s*s*u:p==7?s*s*s*u:s*s*s*s*u;
      a[i]=(-w[m2]+16*w[m1]-30*u+16*w[p1]-w[p2])*c2-f;
    }
  };
  acc();
  long st=(long)(Tm/dt);
  double sp=0,sk=0,sx=0;
  long cnt=0;
  double tb=Tm/20;
  long nb=(long)(tb/dt);
  double E0=0;
  for (long s=1;s<=st;s++) {
    for (int i=0;i<n;i++)
      q[i]+=dt/2*a[i];
    for (int i=0;i<n;i++)
      w[i]+=dt*q[i];
    acc();
    for (int i=0;i<n;i++)
      q[i]+=dt/2*a[i];
    if (s%8==0) {
      double P=0,K=0,X=0;
      for (int i=0;i<n;i++) {
        int p1=i+1<n?i+1:0;
        double u2=w[i]*w[i],d=(w[p1]-w[i])/dx;
        P+=pow(u2,(p+1)/2);
        K+=q[i]*q[i];
        X+=d*d;
      }
      sp+=P/n;
      sk+=K/n;
      sx+=X/n;
      cnt++;
      if (E0==0)
        E0=(K/2+X/2+P/(p+1))/n;
    }
    if (s%nb==0) {
      double P=sp/cnt,K=sk/cnt,X=sx/cnt,th=P/(K+X);
      printf("t=%7.0f (%.0f osc.)  theta=%.4f  p/e=%.4f  virial defect %.3f  energy drift %.1e\n",s*dt,s*dt/9.3,th,(1-2*th/(p+1))/(1+2*th/(p+1)),(K-X-P)/P,(K/2+X/2+P/(p+1))/E0-1);
      sp=sk=sx=0;
      cnt=0;
    }
  }
}
