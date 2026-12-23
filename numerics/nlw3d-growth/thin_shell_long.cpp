// Thin-shell model w_XY = -w^7 on 0<=X<=1, w(0,Y)=0, w_X(X,0)=f(X), for very long times: does smooth data grow or break up?
// Explicit second-order characteristic scheme on X = zeta^(5/4), Y = N sigma^(35/4); the oscillations of the one-phase self-similar solution are evenly spread there.
// usage: thin_shell_long LOG10N n m DATA SEED    DATA = 0: f = 1; DATA = k: k random Legendre modes, |f| <= 1
// Output for Y = 10^10 ... N: sup|w_X|; on X > 1/2: sup, rms, kurtosis of w_X, zeros of w; theta = |<w_X w_Y>|/sqrt(<w_X^2><w_Y^2>) on X in (.3,.5), (.5,.7), (.7,.85), (.85,1) (1 = one phase)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std;
static inline double p7(double a){double b=a*a*a;return b*b*a;}
int main(int c,char**v){
  double lN=atof(v[1]);long n=atol(v[2]),m=atol(v[3]);int data=atoi(v[4]);int seed=c>5?atoi(v[5]):1;
  vector<double>X(n+1),w(n+1),dX(n),wo(n+1);
  for(long i=0;i<=n;i++)X[i]=pow(double(i)/n,1.25);
  for(long i=0;i<n;i++)dX[i]=X[i+1]-X[i];
  mt19937 g(seed);normal_distribution<double>nd;
  vector<double>c1(data>0?data:1);for(auto&z:c1)z=nd(g);
  auto f=[&](double x){ if(data==0)return 1.0; double s=0,t=2*x-1,a=1,b=t;  // Legendre modes
     for(int k=0;k<data;k++){s+=c1[k]*a;double q=((2*k+3)*t*b-(k+1)*a)/(k+2);a=b;b=q;}return s;};
  double mx=0;for(int i=0;i<=4000;i++)mx=max(mx,fabs(f(i/4000.)));
  w[0]=0;for(long i=0;i<n;i++){double a=X[i],b=X[i+1];w[i+1]=w[i]+(b-a)*(f(a)+4*f(.5*(a+b))+f(b))/6/mx;}
  double N=pow(10.,lN),Yold=0;double next=0;
  auto rep=[&](double Y,double dY){
    double s=0,sh=0,E=0,V4=0,E0=0;long zc=0;double wm=0;
    for(long i=0;i<n;i++){double d=(w[i+1]-w[i])/dX[i];s=max(s,fabs(d));if(X[i]>.5){sh=max(sh,fabs(d));E+=d*d*dX[i];V4+=d*d*d*d*dX[i];E0+=dX[i];if(w[i]*w[i+1]<0)zc++;wm=max(wm,fabs(w[i]));}}
    printf("log10Y %6.2f  sup %6.4f outer: sup %6.4f rms %6.4f kurt %5.3f zeros %4ld theta",log10(Y),s,sh,sqrt(E/E0),V4*E0/(E*E),zc);
    double ed[5]={.3,.5,.7,.85,1.};for(int k=0;k<4;k++){double a=0,b=0,q=0;for(long i=0;i<n;i++)if(X[i]>=ed[k]&&X[i]<ed[k+1]){double d=(w[i+1]-w[i])/dX[i],e=.5*(w[i+1]+w[i]-wo[i+1]-wo[i])/dY;a+=d*d*dX[i];b+=e*e*dX[i];q+=d*e*dX[i];}printf(" %5.3f",fabs(q)/sqrt(a*b));}
    printf("\n");fflush(stdout);};
  double st=(lN-10)/14;next=10;
  for(long j=0;j<m;j++){
    double Y=N*pow(double(j+1)/m,8.75),dY=Y-Yold;Yold=Y;
    bool last=log10(Y)>=next-1e-9;if(last)wo=w;double left=0,diag=w[0];           // left = w(i,j+1), diag = w(i,j)
    for(long i=0;i<n;i++){
      double up=w[i+1];                // w(i+1,j)
      double nw=up+left-diag-dX[i]*dY*p7(.5*(up+left));
      diag=up;w[i+1]=nw;left=nw;
    }
    if(last){rep(Y,dY);while(next<=log10(Y)+1e-9)next+=st;}
  }
}
