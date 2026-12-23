// Continuation of real radial DSS profiles (antiperiodic in tau) with the two-sided solver.
//   shom SEED J H n KAP OUT SECONDS [STATE]   fixed kap, weight g = (1 - s x)^{-(p-1)}, arclength in s from 0 towards 1; saves OUT.state on the way
//   last STATE J H n KAP OUT SECONDS          from a state with s close to 1 to s = 1 (small steps, the centre data are sensitive there); OUT has the weight 16 (1-x)^{-6}
//   arc SOLUTION J H n DS STEPS SECONDS OUT [DIRECTION]   weight 16 (1-x)^{-6}, arclength in kap
//   homot SEED J H n KAP OUT SECONDS          one-sided shooting, only useful for small s
// SEED: "0 c1 s1 c3 s3 ... log T" (cosine and sine coefficients of the odd harmonics of the cone data).
// SOLUTION: cone data, centre data -F_x(1,.), log T, kap. STATE: the same with s in place of kap and the weight (1 - s x)^{-6}.
// J: harmonics in the unknowns, H: harmonics kept in the flow, n: points on half a period (at least 3H).
#include "two_sided_shooting.hpp"
typedef vector<V> Mat;
static double nrm(const V&r) {
  double s=0;
  for (double v:r)
    s+=v*v;
  return sqrt(s);
}
static bool solve(Mat A,V b,V&x) {
  int m=b.size();
  for (int c=0;c<m;c++) {
    int q=c;
    for (int i=c+1;i<m;i++)
      if (fabs(A[i][c])>fabs(A[q][c]))
        q=i;
    swap(A[c],A[q]);
    swap(b[c],b[q]);
    if (fabs(A[c][c])<1e-300)
      return false;
    for (int i=c+1;i<m;i++) {
      double f=A[i][c]/A[c][c];
      if (f==0)
        continue;
      for (int j=c;j<m;j++)
        A[i][j]-=f*A[c][j];
      b[i]-=f*b[c];
    }
  }
  for (int c=m-1;c>=0;c--) {
    for (int j=c+1;j<m;j++)
      b[c]-=A[c][j]*b[j];
    b[c]/=A[c][c];
  }
  x=b;
  return true;
}
template<class Fn> double lm(Fn res,V&z,int it,double tol) {
  V r;
  if (!res(z,r))
    return 1e9;
  double f=nrm(r),mu=1e-5;
  int m=z.size();
  for (int k=0;k<it&&f>tol;k++) {
    Mat Jm(m);
    bool ok=true;
    for (int j=0;j<m;j++) {
      double e=3e-8;
      V zp=z,rp;
      zp[j]+=e;
      if (!res(zp,rp)) {
        ok=false;
        break;
      }
      Jm[j].resize(r.size());
      for (size_t i=0;i<r.size();i++)
        Jm[j][i]=(rp[i]-r[i])/e;
    }
    if (!ok)
      return f;
    Mat N(m,V(m));
    V g(m);
    for (int i=0;i<m;i++) {
      for (int j=0;j<=i;j++) {
        double s=0;
        for (size_t q=0;q<r.size();q++)
          s+=Jm[i][q]*Jm[j][q];
        N[i][j]=N[j][i]=s;
      }
      double s=0;
      for (size_t q=0;q<r.size();q++)
        s+=Jm[i][q]*r[q];
      g[i]=s;
    }
    bool dn=false;
    for (int t=0;t<12;t++) {
      Mat A=N;
      for (int i=0;i<m;i++)
        A[i][i]+=mu*(N[i][i]+1e-10);
      V d;
      if (solve(A,g,d)) {
        V zn=z,rn;
        for (int i=0;i<m;i++)
          zn[i]-=d[i];
        if (res(zn,rn)&&nrm(rn)<f*(1-1e-4)) {
          z=zn;
          r=rn;
          f=nrm(rn);
          dn=true;
          mu=max(mu*.1,1e-15);
          break;
        }
      }
      mu*=8;
    }
    if (!dn)
      break;
  }
  return f;
}
static Prob P;
static int J;
static double wJ=1;
// one-sided: z = a(2J), log T ; residual F(1)
static bool one(const V&z,V&r) {
  double T=exp(z[2*J]);
  if (!(T>1e-3&&T<200))
    return false;
  V a(z.begin(),z.begin()+2*J),F,G;
  if (!P.inward(a,T,1.0,F,G))
    return false;
  r=F;
  return true;
}
// two-sided: z = a(2J), m(2J), log T, kap
static bool two(const V&z,V&r) {
  double T=exp(z[4*J]);
  if (!(T>1e-3&&T<200))
    return false;
  P.kap=z[4*J+1];
  V a(z.begin(),z.begin()+2*J),m(z.begin()+2*J,z.begin()+4*J),F,G,F2,G2;
  if (!P.inward(a,T,P.xm,F,G)||!P.outward(m,T,1-P.xm,F2,G2))
    return false;
  int N=F.size();
  r.assign(2*N+1,0.0);
  double w=2*M_PI/T;
  for (int i=0;i<N;i++) {
    r[i]=F[i]-F2[i];
    r[N+i]=(G[i]-G2[i])/(1+w*(i/2*2+1));
  }
  r[2*N]=z[2*J+1];
  return true;
}
static void show(const V&z,double r,double el) {
  V a(z.begin(),z.begin()+2*J),g(P.n);
  a.resize(2*P.H,0.0);
  P.toGrid(a.data(),g.data());
  double sa=0;
  for (double q:g)
    sa=max(sa,fabs(q));
  V m(z.begin()+2*J,z.begin()+4*J);
  m.resize(2*P.H,0.0);
  P.toGrid(m.data(),g.data());
  double sm=0;
  for (double q:g)
    sm=max(sm,fabs(q));
  double T=exp(z[4*J]);
  printf("kap=%.5f omega=%.4f (T=%.4f) |res|=%.1e  sup cone %.4f, sup centre |u| %.4f, last modes %.0e %.0e  (%.0fs)\n",z[4*J+1],2*M_PI/T,T,r,sa,sm,hypot(z[2*J-2],z[2*J-1])/sa,hypot(z[4*J-2],z[4*J-1])/sm,el);
  fflush(stdout);
}
int main(int c,char**v) {
  string mode=v[1];
  auto t0=chrono::steady_clock::now();
  auto el=[&]() {
    return chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  };
  if (mode=="homot") {
    // seed file (0 coeffs logT), J H n kap out
    FILE*f=fopen(v[2],"r");
    V z0;
    double q;
    while (fscanf(f,"%lf",&q)==1)
      z0.push_back(q);
    fclose(f);
    int J0=((int)z0.size()-2)/2;
    J=atoi(v[3]);
    P.J=J;
    P.H=atoi(v[4]);
    P.n=atoi(v[5]);
    P.kap=atof(v[6]);
    P.init();
    V z(2*J+1,0.0);
    for (int j=1;j<=min(J,J0);j++) {
      z[2*j-2]=z0[2*j-1];
      z[2*j-1]=z0[2*j];
    }
    z[2*J]=z0.back();
    double s=0,ds=.05;
    V zp;
    double sp=0;
    bool have=false;
    V z1;
    while (true) {
      P.s=s;
      P.cw=1;
      V y=z;
      double r=lm(one,y,20,1e-9);
      printf("s=%.4f |F(1)|=%.1e omega=%.4f  (%.0fs)\n",s,r,2*M_PI/exp(y[2*J]),el());
      fflush(stdout);
      if (r<1e-4) {
        V zn=y;
        double nx=min(s+ds,.93);
        if (have&&s>sp)
          for (size_t i=0;i<y.size();i++)
            zn[i]=y[i]+(y[i]-zp[i])*(nx-s)/(s-sp);
        zp=y;
        sp=s;
        have=true;
        z1=y;
        if (s>=.93-1e-9)
          break;
        z=zn;
        s=nx;
        ds=min(ds*1.6,.08);
      } else {
        ds*=.5;
        if (!have||ds<1e-3)
          return 1;
        double nx=sp+ds;
        z=zp;
        s=nx;
      }
      if (el()>atof(v[8]))
        break;
    }
    // switch to s=1, cw=16: F -> F*16^{-1/6}
    P.s=sp;
    P.cw=1;
    V a(z1.begin(),z1.begin()+2*J),F,G;
    P.inward(a,exp(z1[2*J]),1.0,F,G);
    V y(4*J+2,0.0);
    double sc=pow(16.,-1./6);
    for (int i=0;i<2*J;i++) {
      y[i]=z1[i]*sc;
      y[2*J+i]=-G[i]*sc;
    }
    y[4*J]=z1[2*J];
    y[4*J+1]=atof(v[6]);
    // rotate phase so that the sine part of the first centre mode vanishes
    double ph=atan2(y[2*J+1],y[2*J]);
    for (int b=0;b<2;b++)
      for (int j=0;j<J;j++) {
        double&c1=y[2*J*b+2*j],&s1=y[2*J*b+2*j+1];
        double A=(2*j+1)*ph,cc=c1*cos(A)+s1*sin(A),ss=-c1*sin(A)+s1*cos(A);
        c1=cc;
        s1=ss;
      }
    P.s=1;
    P.cw=16;
    double k0=atof(v[6]);
    auto fx=[&](const V&z,V&r) {
      V y=z;
      y.push_back(k0);
      return two(y,r);
    };
    V yy(y.begin(),y.end()-1);
    double r=lm(fx,yy,40,1e-10);
    y=yy;
    y.push_back(k0);
    show(y,r,el());
    FILE*o=fopen(v[7],"w");
    for (double w:y)
      fprintf(o,"%.16g ",w);
    fclose(o);
  } else if (mode=="shom") {
    // seed(0 coeffs logT) J H n kap out tlim : arclength in (a,m,logT,s)
    FILE*f=fopen(v[2],"r");
    V z0;
    double q;
    while (fscanf(f,"%lf",&q)==1)
      z0.push_back(q);
    fclose(f);
    int J0=((int)z0.size()-2)/2;
    J=atoi(v[3]);
    P.J=J;
    P.H=atoi(v[4]);
    P.n=atoi(v[5]);
    double k0=atof(v[6]);
    P.kap=k0;
    P.init();
    P.cw=1;
    P.s=0;
    double tl=atof(v[8]);
    V z(2*J+1,0.0);
    for (int j=1;j<=min(J,J0);j++) {
      z[2*j-2]=z0[2*j-1];
      z[2*j-1]=z0[2*j];
    }
    z[2*J]=z0.back();
    double r=lm(one,z,60,1e-8);
    printf("one-sided at s=0: |F(1)|=%.1e omega=%.4f (%.0fs)\n",r,2*M_PI/exp(z[2*J]),el());
    V a(z.begin(),z.begin()+2*J),F,G;
    P.inward(a,exp(z[2*J]),1.0,F,G);
    V y(4*J+2,0.0);
    for (int i=0;i<2*J;i++) {
      y[i]=z[i];
      y[2*J+i]=-G[i];
    }
    y[4*J]=z[2*J];
    y[4*J+1]=0;
    double ph=atan2(y[2*J+1],y[2*J]);
    for (int b=0;b<2;b++)
      for (int j=0;j<J;j++) {
        double&c1=y[2*J*b+2*j],&s1=y[2*J*b+2*j+1];
        double A=(2*j+1)*ph,cc=c1*cos(A)+s1*sin(A),ss=-c1*sin(A)+s1*cos(A);
        c1=cc;
        s1=ss;
      }
    auto rs=[&](const V&y,V&r) {
      if (y.back()<-.2||y.back()>1.0005)
        return false;
      V w=y;
      P.s=y.back();
      w.back()=k0;
      return two(w,r);
    };
    auto fixs=[&](double s,V&y) {
      V u(y.begin(),y.end()-1);
      auto fx=[&](const V&t,V&r) {
        V w=t;
        w.push_back(s);
        return rs(w,r);
      };
      double r=lm(fx,u,30,1e-10);
      y=u;
      y.push_back(s);
      return r;
    };
    auto pr=[&](const V&y,double r) {
      double m=0;
      V a(y.begin()+2*J,y.begin()+4*J),g(P.n);
      a.resize(2*P.H,0.0);
      P.toGrid(a.data(),g.data());
      for (double q:g)
        m=max(m,fabs(q));
      printf("s=%.4f omega=%.4f |res|=%.1e sup m(centre)=%.3f (%.0fs)\n",y.back(),2*M_PI/exp(y[4*J]),r,m,el());
      fflush(stdout);
    };
    double s0=0;
    if (c>9) {
      FILE*f=fopen(v[9],"r");
      V q0;
      double q;
      while (fscanf(f,"%lf",&q)==1)
        q0.push_back(q);
      fclose(f);
      int J1=((int)q0.size()-2)/4;
      fill(y.begin(),y.end(),0.);
      for (int i=0;i<2*min(J,J1);i++) {
        y[i]=q0[i];
        y[2*J+i]=q0[2*J1+i];
      }
      y[4*J]=q0[4*J1];
      s0=q0[4*J1+1];
    }
    r=fixs(s0,y);
    pr(y,r);
    V yb=y;
    r=fixs(s0+(s0>.5?.002:.01),yb);
    pr(yb,r);
    V tg(y.size());
    double n0=0;
    V wt(y.size(),1.0);
    wt[4*J]=.5;
    wt[4*J+1]=1;
    for (size_t i=0;i<y.size();i++) {
      tg[i]=yb[i]-y[i];
      n0+=wt[i]*wt[i]*tg[i]*tg[i];
    }
    n0=sqrt(n0);
    for (auto&t:tg)
      t/=n0;
    V zc=yb;
    double ds=.03;
    int cnt=0;
    while (el()<tl) {
      V zg=zc;
      for (size_t i=0;i<zg.size();i++)
        zg[i]+=ds*tg[i];
      if (zg.back()>1.0||zc.back()>.998) {
        V yy=zg;
        double r=fixs(1.0,yy);
        if (r<1e-4) {
          pr(yy,r);
          double sc=pow(16.,-1./6);
          for (int i=0;i<4*J;i++)
            yy[i]*=sc;
          yy.back()=k0;
          P.s=1;
          P.cw=16;
          auto fx=[&](const V&t,V&r) {
            V w=t;
            w.push_back(k0);
            return two(w,r);
          };
          V u(yy.begin(),yy.end()-1);
          r=lm(fx,u,20,1e-10);
          yy=u;
          yy.push_back(k0);
          show(yy,r,el());
          FILE*o=fopen(v[7],"w");
          for (double w:yy)
            fprintf(o,"%.16g ",w);
          fclose(o);
          return 0;
        }
        ds*=.5;
        if (ds<1e-4)
          break;
        continue;
      }
      auto fa=[&](const V&y,V&r) {
        if (!rs(y,r))
          return false;
        double s=-ds;
        for (size_t i=0;i<y.size();i++)
          s+=wt[i]*wt[i]*tg[i]*(y[i]-zc[i]);
        r.push_back(s);
        return true;
      };
      V yy=zg;
      double r=lm(fa,yy,8,1e-9);
      if (r<5e-5) {
        V t2(y.size());
        double n=0,cs=0;
        for (size_t i=0;i<y.size();i++) {
          t2[i]=yy[i]-zc[i];
          n+=wt[i]*wt[i]*t2[i]*t2[i];
        }
        n=sqrt(n);
        for (size_t i=0;i<y.size();i++) {
          t2[i]/=n;
          cs+=wt[i]*wt[i]*t2[i]*tg[i];
        }
        zc=yy;
        tg=t2;
        if (++cnt%3==0) {
          pr(zc,r);
          FILE*o=fopen((string(v[7])+".state").c_str(),"w");
          for (double w:zc)
            fprintf(o,"%.16g ",w);
          fclose(o);
        }
        if (cs>.97)
          ds=min(ds*1.4,.3);
        else if (cs<.85)
          ds*=.7;
      } else {
        ds*=.5;
        if (ds<1e-4) {
          printf("step too small, res %.1e at s=%.4f\n",r,zc.back());
          break;
        }
      }
    }
  } else if (mode=="last") {
    // STATE J H n kap out tlim : from a state with s close to 1 to s=1, shrinking 1-s geometrically, then rescaling to the weight 16(1-x)^{-6}
    FILE*f=fopen(v[2],"r");
    V q0;
    double q;
    while (fscanf(f,"%lf",&q)==1)
      q0.push_back(q);
    fclose(f);
    int J1=((int)q0.size()-2)/4;
    J=atoi(v[3]);
    P.J=J;
    P.H=atoi(v[4]);
    P.n=atoi(v[5]);
    double k0=atof(v[6]);
    P.kap=k0;
    P.init();
    P.cw=1;
    double tl=atof(v[8]);
    V u(4*J+1,0.0);
    for (int i=0;i<2*min(J,J1);i++) {
      u[i]=q0[i];
      u[2*J+i]=q0[2*J1+i];
    }
    u[4*J]=q0[4*J1];
    double d=1-q0[4*J1+1];
    auto fx=[&](const V&t,V&r) {
      V w=t;
      w.push_back(k0);
      return two(w,r);
    };
    auto sv=[&](const V&u,double s,const char*nm) {
      FILE*o=fopen(nm,"w");
      for (double w:u)
        fprintf(o,"%.16g ",w);
      fprintf(o,"%.16g",s);
      fclose(o);
    };
    auto L=[&](double d) {
      return d>0?d*(1-log(d)):0.;
    };
    // natural variable near s=1
    P.s=1-d;
    double r=lm(fx,u,40,1e-9);
    printf("start s=%.6f |res|=%.1e omega=%.4f (%.0fs)\n",P.s,r,2*M_PI/exp(u[4*J]),el());
    fflush(stdout);
    V up;
    double dp=0;
    double fac=.85;
    while (d>0&&el()<tl) {
      double dn=d*fac;
      if (dn<1e-5)
        dn=0;
      V y=u;
      if (!up.empty())
        for (size_t i=0;i<y.size();i++)
          y[i]+=(u[i]-up[i])*(L(dn)-L(d))/(L(d)-L(dp));
      P.s=1-dn;
      double r=lm(fx,y,14,1e-9);
      if (r<2e-5) {
        up=u;
        dp=d;
        u=y;
        d=dn;
        printf("s=%.6f |res|=%.1e omega=%.4f sup centre %.4f (%.0fs)\n",P.s,r,2*M_PI/exp(u[4*J]),*max_element(u.begin()+2*J,u.begin()+4*J),el());
        fflush(stdout);
        sv(u,P.s,(string(v[7])+".state").c_str());
        fac=max(fac*fac,.3);
      } else {
        fac=sqrt(fac);
        if (fac>.995) {
          printf("stuck at s=%.6f, residual %.1e\n",1-d,r);
          return 1;
        }
      }
    }
    if (d>0)
      return 1;
    double sc=pow(16.,-1./6);
    for (int i=0;i<4*J;i++)
      u[i]*=sc;
    P.s=1;
    P.cw=16;
    r=lm(fx,u,20,1e-10);
    V z=u;
    z.push_back(k0);
    show(z,r,el());
    FILE*o=fopen(v[7],"w");
    for (double w:z)
      fprintf(o,"%.16g ",w);
    fclose(o);
  } else {
    // arclength continuation: solfile J H n ds steps tlim out [direction]
    FILE*f=fopen(v[2],"r");
    V z0;
    double q;
    while (fscanf(f,"%lf",&q)==1)
      z0.push_back(q);
    fclose(f);
    int J0=((int)z0.size()-2)/4;
    J=atoi(v[3]);
    P.J=J;
    P.H=atoi(v[4]);
    P.n=atoi(v[5]);
    P.init();
    P.s=1;
    P.cw=16;
    V z(4*J+2,0.0);
    for (int i=0;i<2*min(J,J0);i++) {
      z[i]=z0[i];
      z[2*J+i]=z0[2*J0+i];
    }
    z[4*J]=z0[4*J0];
    z[4*J+1]=z0[4*J0+1];
    double ds=atof(v[6]);
    double tl=atof(v[8]);
    int dir=c>10?atoi(v[10]):1;
    double k0=z[4*J+1];
    auto fx=[&](const V&y,V&r) {
      V w=y;
      w.push_back(k0);
      return two(w,r);
    };
    V y(z.begin(),z.end()-1);
    double r=lm(fx,y,40,1e-10);
    z=y;
    z.push_back(k0);
    show(z,r,el());
    V y2=y;
    k0+=dir*2e-3;
    r=lm(fx,y2,20,1e-10);
    V zb=y2;
    zb.push_back(k0);
    show(zb,r,el());
    V tg(z.size());
    double n0=0;
    V wt(z.size(),1.0);
    wt[4*J]=.5;
    wt[4*J+1]=2;
    for (size_t i=0;i<z.size();i++) {
      tg[i]=zb[i]-z[i];
      n0+=wt[i]*wt[i]*tg[i]*tg[i];
    }
    n0=sqrt(n0);
    for (auto&t:tg)
      t/=n0;
    V zc=zb;
    for (int k=0;k<atoi(v[7])&&el()<tl;) {
      V zg=zc;
      for (size_t i=0;i<zg.size();i++)
        zg[i]+=ds*tg[i];
      auto fa=[&](const V&y,V&r) {
        if (!two(y,r))
          return false;
        double s=-ds;
        for (size_t i=0;i<y.size();i++)
          s+=wt[i]*wt[i]*tg[i]*(y[i]-zc[i]);
        r.push_back(s);
        return true;
      };
      V yy=zg;
      double r=lm(fa,yy,8,1e-9);
      if (r<2e-5) {
        V t2(z.size());
        double n=0;
        for (size_t i=0;i<z.size();i++) {
          t2[i]=yy[i]-zc[i];
          n+=wt[i]*wt[i]*t2[i]*t2[i];
        }
        n=sqrt(n);
        double cs=0;
        for (size_t i=0;i<z.size();i++) {
          t2[i]/=n;
          cs+=wt[i]*wt[i]*t2[i]*tg[i];
        }
        zc=yy;
        tg=t2;
        k++;
        show(zc,r,el());
        FILE*o=fopen(v[9],"w");
        for (double w:zc)
          fprintf(o,"%.16g ",w);
        fclose(o);
        if (cs>.97)
          ds=min(ds*1.3,.4);
        else if (cs<.85)
          ds*=.7;
      } else {
        ds*=.5;
        if (ds<1e-4) {
          printf("step too small, residual %.1e\n",r);
          break;
        }
      }
    }
  }
}
