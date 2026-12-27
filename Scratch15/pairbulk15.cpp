// Compile via g++ -O3 -std=c++17 -fPIC -shared pairbulk15.cpp -o pairbulk15.so
#include <cmath>
#include <cstdint>
#include <vector>
#include <cassert>
using namespace std;
using ll=int64_t;
static ll modpow(ll a,ll k,ll p) {
  ll r=1;
  for(;k;k>>=1){
    if(k%2)r=r*a%p;
    a=a*a%p;
  }
  return r;
}
extern "C" void paircoeff(int N,int D,double* out,double* paired,double* tangent,double* none){
  vector<int> f(N+1),a(N+1);
  for(int j=1;j*j<N;j+=2)for(int k=2;j*j+k*k<=N;k+=2){
    int p=j*j+k*k;
    a[p]=j;
  }
  out[1]=paired[1]=tangent[1]=none[1]=1;
  for(int n=3;n<=N;n+=2){
    int p=f[n];
    if(p==0){
      p=n;
      if(n<=N/n)for(int j=n*n;j<=N;j+=2*n)if(!f[j])f[j]=n;
      if(p%4==1&&p!=17){
        int b=a[n],c=round(sqrt(p-b*b));
        assert(b>0&&b*b+c*c==p);
        if((b+c)%4!=1)b=-b;
        ll t=modpow(D,(p-1)/4,p);
        a[n]=(t==1?2*b:(t==p-1?-2*b:((b+c*t)%p==0?2*c:-2*c)));
      }else a[n]=0;
    }
    int m=n/p,k=1,r=p;
    while(m%p==0)m/=p,k++,r*=p;
    double q=1./p,chi=p%4==1?1:-1,X=k%2?chi:1;
    double c=(p==17?(D==17?2.:4.):1+q-a[p]*q);
    out[n]=X*(k==1?c-q:c*(1-q))*out[m];
    double y=0,yt=0,yn=0;
    if(p==17){if(k==1)y=yt=yn=-q;}
    else {
      // x=1 for D=17 and x=2 for D=34^2
      // yield a pair over the Gaussian field. x=-1 or x=-2
      // is a rational pair. In each case add the origin.
      // At p=3 and D=34^2 the nonunit root factor needs a correction.
      if(p==3&&D==1156){
        int d=(k==1?1:k==2?2:-3);
        int d1=(k==1?1:k==2?2:3);
        y=k>=4?0:X*d/r;
        yn=k>=4?0:X*d1/r;
      }
      else if(k==1){y=X*(1+chi)*q;yn=X*2*q;}
      // A triple at infinity.
      if(k%3!=1)yt=X*(1-q)*pow(q,(k+2)/3);
    }
    paired[n]=paired[m]*y;tangent[n]=tangent[m]*yt;none[n]=none[m]*yn;
  }
}
