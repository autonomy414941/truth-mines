// Thin-shell limit of the radial equation: w_XY = -w^p on 0 <= X <= 1, w(0,Y) = 0, for 0 <= Y <= N.
// Second-order scheme on a grid refined near the front X = 1, midpoint rule in Y with adaptive steps, and the discrete adjoint.
// Rescaled to 0 <= Y <= 1 and |w_X(X,0)| <= A with A^(p-1) = N. The power p is read from the environment variable PWR (default 7).
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <chrono>
#include <algorithm>
using namespace std;
typedef vector<double> V;
static double now() {
  return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();
}
static int PW=7;
static inline double p6(double t) {
  double s=t*t,r=1;
  for (int k=0;k<(PW-1)/2;k++)
    r*=s;
  return r;
}
struct S1 {
  int n;
  double A,cfl;
  V X,h;
  vector<vector<float>>S;
  vector<double>D;
  S1(int n,double N,double cfl):n(n),A(pow(N,1./(PW-1))),cfl(cfl),X(n+1),h(n+1) {
    for (int i=0;i<=n;i++) {
      double u=1-(double)i/n;
      X[i]=1-u*u;
    }
    for (int i=1;i<=n;i++)
      h[i]=X[i]-X[i-1];
  }
  void W(const V&m,V&w) {
    w.resize(n+1);
    w[0]=0;
    for (int i=1;i<=n;i++)
      w[i]=w[i-1]+.5*h[i]*(m[i]+m[i-1]);
  }
  // m is in units of A
  double fwd(V m,bool sv,V*out=nullptr) {
    V w,a(n+1);
    for (auto&v:m)
      v*=A;
    size_t c=0;
    double Y=0;
    while (Y<1-1e-13) {
      W(m,w);
      double r=0;
      for (int i=0;i<=n;i++)
        r=max(r,p6(w[i])*X[i]);
      if (!isfinite(r))
        return NAN;
      double dt=min(1-Y,cfl/(r+1e-12));
      for (int i=0;i<=n;i++)
        a[i]=m[i]-.5*dt*w[i]*p6(w[i]);
      W(a,w);
      if (sv) {
        if (S.size()<=c)
          S.emplace_back(n+1);
        if (D.size()<=c)
          D.push_back(0);
        auto&f=S[c];
        f.resize(n+1);
        for (int i=0;i<=n;i++)
          f[i]=PW*p6(w[i]);
        D[c]=dt;
      }
      for (int i=0;i<=n;i++)
        m[i]-=dt*w[i]*p6(w[i]);
      Y+=dt;
      c++;
      if (c>60000)
        return NAN;
    }
    if (sv)
      D.resize(c);
    if (out) {
      *out=m;
      for (auto&v:*out)
        v/=A;
    }
    return m[n]/A;
  }
  void adj(V&K) {
    K.assign(n+1,0.);
    V r(n+1),K1(n+1);
    auto R=[&](const vector<float>&f,const V&K,V&r) {
      double s=0;
      r[n]=-f[n];
      for (int i=n-1;i>=0;i--) {
        s+=.5*h[i+1]*(f[i]*K[i]+f[i+1]*K[i+1]);
        r[i]=-f[n]-s;
      }
    };
    for (int j=(int)D.size()-1;j>=0;j--) {
      double dt=D[j];
      R(S[j],K,r);
      for (int i=0;i<=n;i++)
        K1[i]=K[i]+.5*dt*r[i];
      R(S[j],K1,r);
      for (int i=0;i<=n;i++)
        K[i]+=dt*r[i];
    }
  }
};
