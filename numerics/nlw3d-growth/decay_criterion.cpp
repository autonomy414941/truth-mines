#include "radial_flow.hpp"
// Checks D+ sup|m| <= -sup|m|/3 + sup|m|^7/4 along the radial flow (d = 3, p = 7), so that sup|m| < (4/3)^(1/6) = 1.0491 decays.
int main() {
  mt19937_64 g(5);
  normal_distribution<double>N;
  uniform_real_distribution<double>U;
  int n=40;
  Flow f(3,7,n,0,.1);
  const int G=800;
  Mat P(G+1,n);
  V a(n),b(n);
  for (int i=0;i<=G;i++) {
    double x=.5*(1-cos(M_PI*i/G));
    legendre(n,x,a.data(),b.data());
    for (int k=0;k<n;k++)
      P(i,k)=a[k];
  }
  auto sup=[&](const Mat&M) {
    double s=0;
    for (int i=0;i<=G;i++) {
      double t=0;
      for (int k=0;k<n;k++)
        t+=P(i,k)*M(k,0);
      s=max(s,fabs(t));
    }
    return s;
  };
  double worst=-1e9,wu=0;
  int bad=0,tot=0;
  double end=0;
  for (int t=0;t<80;t++) {
    Mat M(n,1);
    int nc=2+(int)(12*U(g));
    for (int k=0;k<nc;k++)
      M(k,0)=N(g)*pow(.8,k);
    double s=sup(M),A=t<40?1.04*(.5+.5*U(g)):3*U(g);
    for (int k=0;k<n;k++)
      M(k,0)*=A/s;
    double S=sup(M),S0=S;
    for (int q=0;q<100;q++) {
      V y(n);
      for (int k=0;k<n;k++)
        y[k]=M(k,0);
      wu=max(wu,f.umax(y)/S);
      double h=.02;
      f.run(M,h,20);
      double S1=sup(M);
      double r=(S1-S)/h-(-S/3+pow(S,7)/4);
      tot++;
      if (r>2e-2*max(1.,pow(S,7)))
        bad++;
      worst=max(worst,r/max(1.,pow(S,7)));
      S=S1;
    }
    if (t<40)
      end=max(end,S/S0);
  }
  printf("steps %d, violations beyond discretisation %d, largest scaled excess %.2e, max |u|/sup|m| = %.4f (should be <= 1)\nbelow the threshold: largest sup|m(2)|/sup|m(0)| = %.4f (free decay %.4f)\n",tot,bad,worst,wu,end,exp(-2./3));
}
