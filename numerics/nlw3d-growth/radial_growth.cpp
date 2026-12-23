#include "radial_flow.hpp"
#include <sstream>
#include <fstream>
// Largest gain |m(T)|_q/|m(0)|_q (q = 12) of the radial self-similar flow, by gradient ascent with a discrete adjoint.
// radial_growth d T cap n nc seconds seed out [warm file]
struct Run {
  Flow&f;
  int n,nq;
  double T,cfl,dt;
  vector<V> us;
  vector<Mat> E;
  vector<double> dts;
  vector<int> cnt;
  Run(Flow&f,double T,double cfl):f(f),n(f.n),nq(f.nq),T(T),cfl(cfl) {
  }
  static void mv(const Mat&A,const V&x,V&y) {
    y.assign(A.r,0.);
    for (int i=0;i<A.r;i++) {
      const double*a=&A.a[(size_t)i*A.c];
      double s=0;
      for (int j=0;j<A.c;j++)
        s+=a[j]*x[j];
      y[i]=s;
    }
  }
  static void mtv(const Mat&A,const V&x,V&y) {
    y.assign(A.c,0.);
    double*__restrict o=y.data();
    for (int i=0;i<A.r;i++) {
      const double*__restrict a=&A.a[(size_t)i*A.c];
      double t=x[i];
      for (int j=0;j<A.c;j++)
        o[j]+=t*a[j];
    }
  }
  V u,q;
  void N(const V&a,V&k,bool sv) {
    mv(f.U,a,u);
    q.resize(nq);
    for (int i=0;i<nq;i++) {
      double s=u[i]*u[i];
      q[i]=u[i]*s*s*s;
    }
    mv(f.W,q,k);
    if (sv)
      us.push_back(u);
  }
  void NT(const V&us,const V&k,V&o) {
    mtv(f.W,k,q);
    for (int i=0;i<nq;i++) {
      double s=us[i]*us[i];
      q[i]*=7*s*s*s;
    }
    mtv(f.U,q,o);
  }
  // forward; returns false if the amplitude leaves the range
  bool fwd(V m,V&out,bool sv,double&umx) {
    int seg=max(5,(int)ceil(T/.06));
    us.clear();
    E.clear();
    dts.clear();
    cnt.clear();
    umx=0;
    double pm=f.umax(m);
    V k1,k2,k3,k4,em,ek,a(n),t(n),r;
    for (int g=0;g<seg;g++) {
      double um=f.umax(m);
      if (!isfinite(um)||um>14)
        return false;
      umx=max(umx,um);
      double ur=max(um,pm);
      pm=um;
      int ns=(int)ceil(T/seg*max(1.,ur*ur*ur)*1.15/cfl)+1;
      double dt=T/seg/ns;
      Mat E1=expmT(f.Lin,dt/2);
      for (int s=0;s<ns;s++) {
        N(m,k1,sv);
        mv(E1,m,em);
        mv(E1,k1,ek);
        for (int i=0;i<n;i++)
          a[i]=em[i]+.5*dt*ek[i];
        N(a,k2,sv);
        for (int i=0;i<n;i++)
          a[i]=em[i]+.5*dt*k2[i];
        N(a,k3,sv);
        for (int i=0;i<n;i++)
          t[i]=em[i]+dt*k3[i];
        mv(E1,t,a);
        N(a,k4,sv);
        for (int i=0;i<n;i++)
          t[i]=em[i]+dt/6*ek[i]+dt/3*(k2[i]+k3[i]);
        mv(E1,t,m);
        for (int i=0;i<n;i++)
          m[i]+=dt/6*k4[i];
      }
      if (sv) {
        E.push_back(E1);
        dts.push_back(dt);
        cnt.push_back(ns);
      }
    }
    out=m;
    return true;
  }
  void bwd(V l,V&g) {
    size_t p=us.size();
    V t,k4(n),em(n),ek(n),k2(n),k3(n),a,s,b;
    for (int j=(int)E.size()-1;j>=0;j--) {
      double dt=dts[j];
      const Mat&E1=E[j];
      for (int c=0;c<cnt[j];c++) {
        p-=4;
        for (int i=0;i<n;i++)
          k4[i]=dt/6*l[i];
        mtv(E1,l,t);
        for (int i=0;i<n;i++) {
          em[i]=t[i];
          ek[i]=dt/6*t[i];
          k2[i]=k3[i]=dt/3*t[i];
        }
        NT(us[p+3],k4,a);
        mtv(E1,a,s);
        for (int i=0;i<n;i++) {
          em[i]+=s[i];
          k3[i]+=dt*s[i];
        }
        NT(us[p+2],k3,a);
        for (int i=0;i<n;i++) {
          em[i]+=a[i];
          k2[i]+=.5*dt*a[i];
        }
        NT(us[p+1],k2,a);
        for (int i=0;i<n;i++) {
          em[i]+=a[i];
          ek[i]+=.5*dt*a[i];
        }
        mtv(E1,ek,s);
        NT(us[p],s,b);
        mtv(E1,em,l);
        for (int i=0;i<n;i++)
          l[i]+=b[i];
      }
    }
    g=l;
  }
};
int main(int ac,char**av) {
  double d=atof(av[1]),T=atof(av[2]),cap=atof(av[3]);
  int n=atoi(av[4]),nc=atoi(av[5]);
  double sec=atof(av[6]);
  int seed=atoi(av[7]);
  const double qq=12;
  Flow f(d,7,n,0,.1);
  Mat Pv(f.nq,n);
  {
    V a(n),b(n);
    for (int i=0;i<f.nq;i++) {
      legendre(n,f.xq[i],a.data(),b.data());
      for (int k=0;k<n;k++)
        Pv(i,k)=a[k];
    }
  }
  Run R(f,T,.2);
  auto lq=[&](const V&z,V*w) {
    double mx=0,s=0;
    V v;
    Run::mv(Pv,z,v);
    for (double t:v)
      mx=max(mx,fabs(t));
    for (int i=0;i<f.nq;i++)
      s+=f.wq[i]*pow(fabs(v[i])/mx,qq);
    if (w) {
      V r(f.nq);
      for (int i=0;i<f.nq;i++)
        r[i]=f.wq[i]*pow(fabs(v[i])/mx,qq-1)*(v[i]>0?1:-1)/(mx*s);
      Run::mtv(Pv,r,*w);
    }
    return log(mx)+log(s)/qq;
  };
  double umx=0;
  auto eval=[&](const V&y,V*gr)->double {
    V z,w1,w0,g;
    if (!R.fwd(y,z,gr!=nullptr,umx))
      return -INFINITY;
    double a=0,b=0;
    for (int i=0;i<n;i++) {
      b=max(b,fabs(z[i]));
      if (i>=n-3)
        a=max(a,fabs(z[i]));
    }
    if (!(a<1e-2*b))
      return -INFINITY;
    double J=lq(z,gr?&w1:nullptr)-lq(y,gr?&w0:nullptr);
    if (gr) {
      R.bwd(w1,g);
      gr->assign(n,0.);
      for (int k=0;k<nc;k++)
        (*gr)[k]=g[k]-w0[k];
    }
    return J;
  };
  mt19937_64 g(seed);
  normal_distribution<double>N;
  uniform_real_distribution<double>U;
  double t0=now();
  if (sec<0) {
    V y(n,0.),gr;
    for (int k=0;k<nc;k++)
      y[k]=N(g)*pow(.7,k);
    double s=cap/f.umax(y);
    for (auto&v:y)
      v*=s;
    eval(y,&gr);
    for (int k:{0,3,nc-1}) {
      V a=y,b=y;
      double e=1e-5;
      a[k]+=e;
      b[k]-=e;
      printf("gradient check k=%d: adjoint %.8f, difference %.8f\n",k,gr[k],(eval(a,nullptr)-eval(b,nullptr))/(2*e));
    }
    return 0;
  }
  struct B {
    double J,um,ux;
    V y;
  };
  vector<B>best;
  vector<V>warm;
  if (ac>9) {
    ifstream h(av[9]);
    string l;
    while (getline(h,l)) {
      stringstream s(l);
      double D,TT;
      int p,m;
      s>>D>>p>>m>>TT;
      V c(max(m,n),0.);
      for (int i=0;i<m;i++)
        s>>c[i];
      c.resize(n);
      for (int i=nc;i<n;i++)
        c[i]=0;
      warm.push_back(c);
    }
  }
  int ns=0;
  while (now()-t0<sec) {
    V y(n,0.);
    if (ns<(int)warm.size())
      y=warm[ns];
    else {
      double rho=.5+.45*U(g);
      for (int k=0;k<nc;k++)
        y[k]=N(g)*pow(rho,k);
    }
    double A=ns<(int)warm.size()?cap:cap*(.4+.6*U(g)),s=A/f.umax(y);
    for (auto&v:y)
      v*=s;
    ns++;
    V gr,dir;
    double J=eval(y,&gr);
    if (!isfinite(J))
      continue;
    dir=gr;
    double st=.2;
    int fl=0;
    for (int it=0;it<150&&now()-t0<sec;it++) {
      double q=nrm(y),gd=0,dn=nrm(dir);
      for (int k=0;k<n;k++)
        gd+=gr[k]*dir[k];
      if (gd<=0) {
        dir=gr;
        dn=nrm(dir);
      }
      if (dn*q<1e-4)
        break;
      bool ok=false;
      V y1(n);
      double J1=0;
      for (int ls=0;ls<7;ls++) {
        for (int k=0;k<n;k++)
          y1[k]=y[k]+st*q*dir[k]/dn;
        double u=f.umax(y1);
        if (u>cap)
          for (auto&v:y1)
            v*=cap/u;
        J1=eval(y1,nullptr);
        if (isfinite(J1)&&J1>J) {
          ok=true;
          break;
        }
        st*=.3;
      }
      if (!ok)
        break;
      st*=1.8;
      double dJ=J1-J;
      V g0=gr;
      y=y1;
      J=eval(y,&gr);
      double a=0,b=0;
      for (int k=0;k<n;k++) {
        a+=gr[k]*(gr[k]-g0[k]);
        b+=g0[k]*g0[k];
      }
      double be=max(0.,a/b);
      for (int k=0;k<n;k++)
        dir[k]=gr[k]+be*dir[k];
      if (dJ<3e-4) {
        if (++fl>4)
          break;
      } else
        fl=0;
    }
    eval(y,nullptr);
    best.push_back({J,f.umax(y),umx,y});
  }
  if (best.empty()) {
    printf("no run\n");
    return 0;
  }
  sort(best.begin(),best.end(),[](const B&a,const B&b){return a.J>b.J;});
  printf("d=%g T=%.2f cap %.1f n=%d nc=%d: %d starts; best gain %.4f (max|u0| %.2f, max|u| on path %.2f), next %.4f %.4f; free %.4f; ratio %.3f\n",d,T,cap,n,nc,ns,exp(best[0].J),best[0].um,best[0].ux,exp(best[min<int>(1,best.size()-1)].J),exp(best[min<int>(2,best.size()-1)].J),exp(-T/3),exp(best[0].J+T/3));
  FILE*o=fopen(av[8],"a");
  for (int i=0;i<3&&i<(int)best.size();i++) {
    fprintf(o,"%.10g 7 %d %.12g",d,n,T);
    for (double v:best[i].y)
      fprintf(o," %.12g",v);
    fprintf(o,"\n");
  }
  fclose(o);
}
