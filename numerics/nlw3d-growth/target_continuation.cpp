// Follows a near-profile in kap for the 3D weight g = (1-x)^{-6} (amplitude rescaled by 16^{1/6}), p = 7: minimises log(<F^8>(x1)/<F^8>(0)) at each kap, with adaptive steps in kap.
// Arguments: seed J n steps kap0 kap1 initial_number_of_steps seconds rng_seed output_prefix [x1] [seconds_per_step]
#include "model_flow.hpp"
#include <map>
V lastF;
static int J=4;
static void synth(const V&q,V&a) {
  a.assign(n,0);
  for (int i=0;i<n;i++) {
    double t=M_PI*i/n,s=0;
    for (int j=1;j<=J;j++)
      s+=q[2*j-2]*cos((2*j-1)*t)+q[2*j-1]*sin((2*j-1)*t);
    a[i]=s;
  }
}
static void pull(const V&ga,V&g) {
  g.assign(2*J,0);
  for (int i=0;i<n;i++) {
    double t=M_PI*i/n;
    for (int j=1;j<=J;j++) {
      g[2*j-2]+=ga[i]*cos((2*j-1)*t);
      g[2*j-1]+=ga[i]*sin((2*j-1)*t);
    }
  }
}
static double fg(const V&z,double x1,V*g) {
  static Ops L;
  double lT=z[2*J];
  if (lT<-4||lT>5)
    return 1e9;
  L.build(exp(lT));
  V a,ga;
  synth(z,a);
  double f=eval(a,L,x1,g?&ga:0);
  if (!g||f>1e8)
    return f;
  pull(ga,*g);
  double e=2e-6;
  static Ops L2;
  L2.build(exp(lT+e));
  double f2=eval(a,L2,x1,0);
  L2.build(exp(lT-e));
  double f1=eval(a,L2,x1,0);
  g->push_back((f2>1e8||f1>1e8)?0:(f2-f1)/(2*e));
  return f;
}
static double dot(const V&a,const V&b) {
  double s=0;
  for (size_t i=0;i<a.size();i++)
    s+=a[i]*b[i];
  return s;
}
static double opt(V&z,double x1,int it) {
  V g;
  double f=fg(z,x1,&g);
  if (f>1e8)
    return f;
  vector<V>S,Y;
  for (int k=0;k<it;k++) {
    V d=g;
    V al(S.size());
    for (int i=(int)S.size()-1;i>=0;i--) {
      al[i]=dot(S[i],d)/dot(S[i],Y[i]);
      for (size_t j=0;j<d.size();j++)
        d[j]-=al[i]*Y[i][j];
    }
    if (!S.empty()) {
      double c=dot(S.back(),Y.back())/dot(Y.back(),Y.back());
      for (auto&v:d)
        v*=c;
    } else {
      double c=.05/sqrt(dot(g,g)+1e-300);
      for (auto&v:d)
        v*=c;
    }
    for (size_t i=0;i<S.size();i++) {
      double b=dot(Y[i],d)/dot(S[i],Y[i]);
      for (size_t j=0;j<d.size();j++)
        d[j]+=(al[i]-b)*S[i][j];
    }
    double gd=-dot(g,d);
    if (gd>=0) {
      d=g;
      gd=-dot(g,g);
      S.clear();
      Y.clear();
    }
    double nd=sqrt(dot(d,d)),t=min(1.0,.15/nd);
    V zn,gn;
    double fn=1e9;
    int ls=0;
    for (;ls<18;ls++) {
      zn=z;
      for (size_t j=0;j<z.size();j++)
        zn[j]-=t*d[j];
      fn=fg(zn,x1,&gn);
      if (fn<f+1e-4*t*gd)
        break;
      t*=.35;
    }
    if (ls==18)
      break;
    V s(z.size()),y(z.size());
    for (size_t j=0;j<z.size();j++) {
      s[j]=zn[j]-z[j];
      y[j]=gn[j]-g[j];
    }
    double df=f-fn;
    z=zn;
    f=fn;
    g=gn;
    if (dot(s,y)>1e-14*sqrt(dot(s,s)*dot(y,y))) {
      S.push_back(s);
      Y.push_back(y);
      if (S.size()>12) {
        S.erase(S.begin());
        Y.erase(Y.begin());
      }
    }
    if (df<1e-6*(1+fabs(f)))
      break;
  }
  return f;
}
static void start(const V&z) {
  Ops L;
  L.build(exp(z[2*J]));
  V a;
  synth(z,a);
  X0=min(.05,.08*seriesRadius(a,L));
}
static double finer(const V&z,double x1) {
  int n0=n,s0=NST;
  n=n*3/2;
  NST*=2;
  Ops L;
  L.build(exp(z[2*J]));
  V a;
  synth(z,a);
  double v=eval(a,L,x1,0);
  n=n0;
  NST=s0;
  return v;
}
int main(int c,char**v) {
  FILE*f0=fopen(v[1],"r");
  V z0;
  double q;
  while (fscanf(f0,"%lf",&q)==1)
    z0.push_back(q);
  fclose(f0);
  int J0=((int)z0.size()-2)/2;
  J=atoi(v[2]);
  n=atoi(v[3]);
  NST=atoi(v[4]);
  double k0=atof(v[5]),k1=atof(v[6]);
  int nk=atoi(v[7]);
  double tl=atof(v[8]);
  mt19937 g(atoi(v[9]));
  double x1=c>11?atof(v[11]):.9;
  K=10;
  p=7;
  weight=1;
  normal_distribution<double>N;
  uniform_real_distribution<double>U;
  V z(2*J+1,0.);
  for (int j=0;j<2*min(J,J0);j++)
    z[j]=z0[j+1]*pow(16.,1./6);
  z[2*J]=z0.back();
  auto t0=chrono::steady_clock::now();
  auto el=[&]() {
    return chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  };
  // adaptive steps in kap; nk is the initial number of steps, tl the time limit
  double dk=(k1-k0)/nk,k=k0;
  bool first=true;
  int fails=0;
  double per=c>12?atof(v[12]):4;
  while (el()<tl) {
    kap=k;
    V zb;
    double fb=1e9;
    int kicks=0,rej=0;
    double t1=el()+per*(1+fails);
    auto tryit=[&](V y,int it) {
      start(y);
      double f=opt(y,x1,it);
      if (f>1e8)
        return;
      if (f<fb-1e-7) {
        double ff=finer(y,x1);
        if (fabs(ff-f)<.03*(1+fabs(f))) {
          fb=f;
          zb=y;
        } else
          rej++;
      }
    };
    tryit(z,150);
    while (el()<t1) {
      V y=(fb<1e8&&U(g)<.8)?zb:z;
      double m=0;
      for (int j=0;j<2*J;j++)
        m=max(m,fabs(y[j]));
      double s=pow(10,-6+4.6*U(g));
      for (int j=0;j<2*J;j++)
        y[j]+=s*m*N(g)/(1+j/2);
      y[2*J]+=s*N(g);
      if (U(g)<.3) {
        double q=1-.03*U(g);
        for (int j=0;j<2*J;j++)
          y[j]*=q;
      }
      tryit(y,80);
      kicks++;
    }
    if (fb>1e8) {
      if (first||fabs(dk)<2e-3||fails>4) {
        printf("lost at kap=%.4f (step %.4f, %d unresolved)\n",k,dk,rej);
        break;
      }
      k-=dk;
      dk*=.5;
      k+=dk;
      fails++;
      continue;
    }
    fails=0;
    first=false;
    z=zb;
    V a;
    synth(z,a);
    double m=0;
    for (double u:a)
      m=max(m,fabs(u));
    start(z);
    printf("kap=%.4f J=%d: log <F^8>(%.2f)/<F^8>(0) = %.4f (finer %.4f), omega=%.3f, sup cone %.3f, kicks %d, unresolved %d\n",kap,J,x1,fb,finer(z,x1),2*M_PI/exp(z[2*J]),m/pow(16.,1./6),kicks,rej);
    fflush(stdout);
    char nm[200];
    snprintf(nm,200,"%s_%.3f.txt",v[10],kap);
    FILE*o=fopen(nm,"w");
    fprintf(o,"0 ");
    for (int j=0;j<2*J;j++)
      fprintf(o,"%.15g ",z[j]/pow(16.,1./6));
    fprintf(o,"%.15g",z[2*J]);
    fclose(o);
    if (fabs(k-k1)<1e-9)
      break;
    dk=copysign(min(fabs(dk)*1.3,.05),dk);
    if ((k1-k-dk)*dk<0)
      dk=k1-k;
    k+=dk;
  }
}
