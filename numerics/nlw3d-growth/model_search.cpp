// Minimises log(<F^8>(1)/<F^8>(0)) over the cone data (J odd harmonics) and the period, for a sequence of kap, starting from a seed file.
// A candidate is accepted only if a grid with 1.5 times the points and twice the steps gives the same value within tol.
// Arguments: seed J n steps kap0 kap1 nk seconds output_prefix rng_seed tol
#include "model_flow.hpp"
V lastF;
static int J=6;
static int anti=1;
static void synth(const V&q,V&a) {
  a.assign(n,0);
  for (int i=0;i<n;i++) {
    double t=M_PI*i/n;
    double s=anti?0:q[0];
    for (int j=1;j<=J;j++) {
      int h=anti?2*j-1:j;
      s+=q[2*j-1]*cos(h*t)+q[2*j]*sin(h*t);
    }
    a[i]=s;
  }
}
static void pull(const V&ga,V&g) {
  g.assign(2*J+1,0);
  for (int i=0;i<n;i++) {
    double t=M_PI*i/n;
    if (!anti)
      g[0]+=ga[i];
    for (int j=1;j<=J;j++) {
      int h=anti?2*j-1:j;
      g[2*j-1]+=ga[i]*cos(h*t);
      g[2*j]+=ga[i]*sin(h*t);
    }
  }
}
static double fg(const V&z,double x1,V*g) {
  // z = coefficients + log T
  static Ops L;
  double lT=z[2*J+1];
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
  Ops L2;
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
static double lbfgs(V&z,double x1,int it,double tend,chrono::steady_clock::time_point t0) {
  V g;
  double f=fg(z,x1,&g);
  if (f>1e8)
    return f;
  vector<V> S,Y;
  for (int k=0;k<it;k++) {
    if (chrono::duration<double>(chrono::steady_clock::now()-t0).count()>tend)
      break;
    V d=g;
    vector<double> al(S.size());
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
    double nd=sqrt(dot(d,d));
    double t=min(1.0,.1/nd);
    V zn,gn;
    double fn=1e9;
    int ls=0;
    for (;ls<25;ls++) {
      zn=z;
      for (size_t j=0;j<z.size();j++)
        zn[j]-=t*d[j];
      fn=fg(zn,x1,&gn);
      if (fn<f+1e-4*t*gd)
        break;
      t*=.4;
    }
    if (ls==25)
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
    if (df<1e-9*fabs(f))
      break;
  }
  return f;
}
static void start(const V&z) {
  Ops L;
  L.build(exp(z[2*J+1]));
  V a;
  synth(z,a);
  X0=.08*seriesRadius(a,L);
}
static double finer(const V&z,double*Pr,double*Pmn,double*xm) {
  int n0=n,s0=NST;
  n=n*3/2;
  NST=NST*2;
  Ops L;
  L.build(exp(z[2*J+1]));
  V a;
  synth(z,a);
  double v=eval(a,L,1.0,0,xm,Pr,Pmn);
  n=n0;
  NST=s0;
  return v;
}
int main(int c,char**v) {
  FILE*f=fopen(v[1],"r");
  V z0;
  double q;
  while (fscanf(f,"%lf",&q)==1)
    z0.push_back(q);
  fclose(f);
  int J0=((int)z0.size()-2)/2;
  J=atoi(v[2]);
  n=atoi(v[3]);
  NST=atoi(v[4]);
  double k0=atof(v[5]),k1=atof(v[6]);
  int nk=atoi(v[7]);
  double tl=atof(v[8]);
  mt19937 g(atoi(v[10]));
  double tol=atof(v[11]);
  normal_distribution<double>N;
  K=10;
  p=7;
  V z(2*J+2,0.0);
  for (int j=0;j<=2*min(J,J0);j++)
    z[j]=z0[j];
  z[2*J+1]=z0.back();
  auto t0=chrono::steady_clock::now();
  auto el=[&]() {
    return chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  };
  for (int i=0;i<=nk;i++) {
    kap=k0+(nk?(k1-k0)*i/nk:0);
    double te=(i+1)*tl/(nk+1);
    start(z);
    V zb=z;
    double Pr=0,Pm=0,xm=0;
    double fb=fg(z,1.0,0);
    int tries=0,rej=0;
    double fine=finer(z,&Pr,&Pm,&xm);
    bool ok=fabs(fine-fb)<tol;
    if (!ok)
      fb=1e8;
    V y=z;
    double fy=lbfgs(y,1.0,400,te,t0);
    double ff=finer(y,&Pr,&Pm,&xm);
    if (fabs(ff-fy)<tol&&fy<fb) {
      fb=fy;
      zb=y;
      fine=ff;
    } else if (fy<fb)
      rej++;
    while (el()<te-.3) {
      y=fb<1e7?zb:z;
      double am=0;
      for (int j=0;j<=2*J;j++)
        am=max(am,fabs(y[j]));
      double s=pow(10,-3+2.3*(g()%1000)/1000.);
      for (int j=1;j<=2*J;j++)
        y[j]+=s*am*N(g)/(1+j/2);
      y[2*J+1]+=s*N(g);
      start(y);
      fy=lbfgs(y,1.0,400,te,t0);
      tries++;
      if (fy<fb-1e-6) {
        ff=finer(y,&Pr,&Pm,&xm);
        if (fabs(ff-fy)<tol) {
          fb=fy;
          zb=y;
          fine=ff;
        } else
          rej++;
      }
    }
    start(zb);
    double r=finer(zb,&Pr,&Pm,&xm);
    V a;
    synth(zb,a);
    double m=0;
    for (double w:a)
      m=max(m,fabs(w));
    printf("kap=%.4f J=%d: log P(1)/P(0) = %.4f (finer %.4f), max P/P0 %.3f, T=%.3f, sup|a|=%.3f, kicks %d, rejected %d\n",kap,J,fb,r,Pr,exp(zb[2*J+1]),m,tries,rej);
    fflush(stdout);
    if (fb<1e7) {
      z=zb;
      char nm[200];
      snprintf(nm,200,"%s_%.4f.txt",v[9],kap);
      FILE*o=fopen(nm,"w");
      for (double w:z)
        fprintf(o,"%.15g ",w);
      fclose(o);
    }
  }
}
