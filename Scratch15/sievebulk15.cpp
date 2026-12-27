// CM reciprocal coefficients by the primary Gaussian prime formula.
// Non-analytic diagnostics. The small primes go in the archimedean factor.
#include <vector>
#include <cmath>
#include <cassert>
#include <cstdint>
using namespace std;
using ll=int64_t;
ll power(ll a,ll k,ll p){
  ll r=1;
  while(k){if(k%2) r=r*a%p;a=a*a%p;k/=2;}return r;
}
extern "C" void coefficients(int N,int D,double* out){
  assert(N>100&&N<500000000);
  vector<int> f(N+1),odd(N+1),c(N+1); c[1]=1;
  for(int i=2;i<=N;i++) if(!f[i]) {
    f[i]=i;
    if(ll(i)*i<=N)for(int j=i*i;j<=N;j+=i)if(!f[j])f[j]=i;
  }
  for(int j=1;j*j<=N;j+=2) for(int k=2;k*k+j*j<=N;k+=2) {
    int p=j*j+k*k;
    if(f[p]==p) odd[p]=j;
  }
  for(int n=2;n<=N;n++){
    int p=f[n],m=n/p;
    if(p<=7||p==17) continue;
    if(n==p) {
      if(p%4!=1)continue;
      int a=odd[p],b=round(sqrt(p-a*a));
      assert(a>0&&a*a+b*b==p);
      if((a+b)%4!=1) a=-a;
      ll t=power(D,(p-1)/4,p);
      int ap;
      if(t==1)ap=2*a;
      else if(t==p-1)ap=-2*a;
      else if((a+b*t)%p==0)ap=2*b;
      else {assert((a-b*t)%p==0);ap=-2*b;}
      c[p]=-ap;
    }
    else if(m%p) c[n]=c[p]*c[m];
    else if((m/p)%p) c[n]=p*c[m/p];
  }
  for(int n=1;n<=N;n++)out[n]=double(c[n])/n;
}
