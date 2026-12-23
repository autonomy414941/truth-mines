// Random-start search for real radial DSS profiles with the 3D weight g = (1-x)^{-6} (amplitude rescaled by 16^{1/6}), p = 7, F antiperiodic in tau.
// Minimises log(<F^8>(x1)/<F^8>(0)) for x1 growing from 0.3 to 0.9 (statistics at 0.3, 0.5, 0.7, 0.9) over J odd harmonics and the period. An exact profile has F(1,.) = 0, so the value becomes very negative.
// kap = 1/3 is the wave equation in d = 3. Control: kap = -2, where an exact profile exists (omega = 7.444). The search finds near-profiles there (omega 4.1 to 4.8), not that exact profile.
// Every stage is repeated on a grid with 1.5 times the points and twice the steps; candidates that differ by more than 3% are counted as unresolved.
// Arguments: kap J n steps seconds rng_seed omega_min omega_max amp_min amp_max output_prefix [all]   (amplitudes times 16^{1/6}; "all" saves every hit)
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
  kap=atof(v[1]);
  J=atoi(v[2]);
  n=atoi(v[3]);
  NST=atoi(v[4]);
  double tl=atof(v[5]);
  mt19937 g(atoi(v[6]));
  double w0=atof(v[7]),w1=atof(v[8]),a0=atof(v[9]),a1=atof(v[10]);
  K=10;
  p=7;
  weight=1;
  normal_distribution<double>N;
  uniform_real_distribution<double>U;
  auto t0=chrono::steady_clock::now();
  auto el=[&]() {
    return chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  };
  const double xs[]={.3,.5,.7,.9};
  int cnt=0,dead=0,unres=0,good=0;
  vector<vector<double>> st(4);
  double best=1e9;
  V zb;
  while (el()<tl) {
    V z(2*J+1);
    double amp=a0*pow(a1/a0,U(g)),sl=U(g)*2;
    for (int j=1;j<=J;j++) {
      double s=pow(2*j-1,-sl);
      z[2*j-2]=s*N(g);
      z[2*j-1]=s*N(g);
    }
    V a;
    synth(z,a);
    double m=0;
    for (double q:a)
      m=max(m,fabs(q));
    for (int j=0;j<2*J;j++)
      z[j]*=amp/m;
    z[2*J]=log(2*M_PI/(w0*pow(w1/w0,U(g))));
    cnt++;
    double f=0;
    int s=0;
    // adaptive stages: enlarge x1 by at most 0.1, less if the solution would grow too much; drop unresolved candidates
    double x1=.3;
    start(z);
    f=opt(z,x1,80);
    if (f>1e8) {
      dead++;
      continue;
    }
    double ff=finer(z,x1);
    if (fabs(ff-f)>.03*(1+fabs(f))) {
      unres++;
      continue;
    }
    auto rec=[&](double x,double f) {
      for (int q=0;q<4;q++)
        if (fabs(x-xs[q])<1e-9)
          st[q].push_back(f);
    };
    rec(x1,f);
    bool ok=true;
    if (f<-1e-3)
      good++;
    while (x1<.9-1e-9) {
      double nx=.9;
      for (double q:xs)
        if (q>x1+1e-9) {
          nx=q;
          break;
        }
      double d=min(.1,nx-x1);
      while (d>2e-3) {
        double t=fg(z,x1+d,0);
        if (t<f+3||t<-1)
          break;
        d*=.6;
      }
      if (d<=2e-3) {
        ok=false;
        break;
      }
      x1+=d;
      if (fabs(x1-nx)<1e-6)
        x1=nx;
      start(z);
      f=opt(z,x1,40);
      if (f>1e8) {
        ok=false;
        break;
      }
      ff=finer(z,x1);
      if (fabs(ff-f)>.03*(1+fabs(f))) {
        ok=false;
        unres++;
        break;
      }
      rec(x1,f);
      if (f>-1e-3)
        break;
    }
    s=ok&&x1>.9-1e-9?4:0;
    if (s==4&&f<-5&&c>12) {
      V a;
      synth(z,a);
      double m=0;
      for (double q:a)
        m=max(m,fabs(q));
      char nm[200];
      snprintf(nm,200,"%s_%d.txt",v[11],cnt);
      printf("  hit %d: %.2f omega=%.3f sup cone %.3f\n",cnt,f,2*M_PI/exp(z[2*J]),m/pow(16.,1./6));
      FILE*o=fopen(nm,"w");
      fprintf(o,"0 ");
      for (int j=0;j<2*J;j++)
        fprintf(o,"%.15g ",z[j]/pow(16.,1./6));
      fprintf(o,"%.15g",z[2*J]);
      fclose(o);
    }
    if (st[3].size()&&s==4&&f<best) {
      double ff=finer(z,.9);
      if (fabs(ff-f)<.02*(1+fabs(f))) {
        best=f;
        zb=z;
        V a;
        synth(z,a);
        double m=0;
        for (double q:a)
          m=max(m,fabs(q));
        printf("  start %d: log ratio at 0.9 = %.3f (finer grid %.3f), omega=%.3f, sup cone (true scale) %.3f  (%.0fs)\n",cnt,f,ff,2*M_PI/exp(z[2*J]),m/pow(16.,1./6),el());
        fflush(stdout);
        FILE*o=fopen((string(v[11])+".txt").c_str(),"w");
        fprintf(o,"0 ");
        for (int j=0;j<2*J;j++)
          fprintf(o,"%.15g ",z[j]/pow(16.,1./6));
        fprintf(o,"%.15g",z[2*J]);
        fclose(o);
      }
    }
  }
  printf("kap=%.4f J=%d: %d starts, %d ran away at once, %d unresolved, %d below -0.001 at x1=0.3\n",kap,J,cnt,dead,unres,good);
  for (int s=0;s<4;s++) {
    auto&q=st[s];
    sort(q.begin(),q.end());
    if (q.empty()) {
      printf("  x1=%.2f: none\n",xs[s]);
      continue;
    }
    int lo=0;
    for (double u:q)
      if (u<-5)
        lo++;
    printf("  x1=%.2f: %zu reached; best %.6f, 2nd %.6f, median %.4f; below -5: %d\n",xs[s],q.size(),q[0],q.size()>1?q[1]:0.,q[q.size()/2],lo);
  }
}
