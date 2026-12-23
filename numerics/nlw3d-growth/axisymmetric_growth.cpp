#include "axisymmetric_flow.hpp"
#include <sstream>
#include <fstream>
// axisymmetric_growth T cap n L nc L0 seconds seed out [par] [warmfile]: largest L^12 gain of m = V^(1/3) d_U(ru) over axisymmetric data (l <= L0, nc modes each)
int main(int ac,char**av) {
  double T=atof(av[1]),cap=atof(av[2]);
  int n=atoi(av[3]),L=atoi(av[4]),nc=atoi(av[5]),L0=atoi(av[6]);
  double sec=atof(av[7]);
  int seed=atoi(av[8]),par=ac>10?atoi(av[10]):0;
  const double qq=12;
  Axi f(n,L,par);
  ARun R(f,T,.2);
  Axi F(n+14,L+6,par);
  ARun R2(F,T,.12);
  int K=f.ls.size();
  auto lq=[&](Axi&f,const V&z,V*w) {
    V g;
    f.val(f.phi,z,g);
    double mx=0,s=0;
    for (double t:g)
      mx=max(mx,fabs(t));
    for (int i=0;i<f.nq;i++)
      for (int j=0;j<f.nm;j++)
        s+=f.wq[i]*f.wm[j]*pow(fabs(g[(size_t)i*f.nm+j])/mx,qq);
    if (w) {
      for (int i=0;i<f.nq;i++)
        for (int j=0;j<f.nm;j++) {
          double&t=g[(size_t)i*f.nm+j];
          t=f.wq[i]*f.wm[j]*pow(fabs(t)/mx,qq-1)*(t>0?1:-1)/(mx*s);
        }
      f.valT(f.phi,g,*w);
    }
    return log(mx)+log(s)/qq;
  };
  vector<char> fr(f.N,0);
  for (int k=0;k<K;k++)
    if (f.ls[k]<=L0)
      for (int a=0;a<min(nc,f.dim[k]);a++)
        fr[f.off[k]+a]=1;
  auto tail=[&](const V&z) {
    double a=0,b=0;
    for (int k=0;k<K;k++)
      for (int i=0;i<f.dim[k];i++) {
        double v=fabs(z[f.off[k]+i]);
        b=max(b,v);
        if (i>=f.dim[k]-2||k==K-1)
          a=max(a,v);
      }
    return a/b;
  };
  auto eval=[&](const V&y,V*gr)->double {
    V z,w1,w0,g;
    if (!R.fwd(y,z,gr!=nullptr))
      return -INFINITY;
    if (!(tail(z)<2e-2))
      return -INFINITY;
    double J=lq(f,z,gr?&w1:nullptr)-lq(f,y,gr?&w0:nullptr);
    if (gr) {
      R.bwd(w1,g);
      gr->assign(f.N,0.);
      for (int i=0;i<f.N;i++)
        if (fr[i])
          (*gr)[i]=g[i]-w0[i];
    }
    return J;
  };
  auto up=[&](const V&y) {
    V c(F.N,0.);
    for (int k=0;k<K;k++)
      for (int a=0;a<f.dim[k];a++)
        c[F.off[k]+a]=y[f.off[k]+a];
    return c;
  };
  mt19937_64 g(seed);
  normal_distribution<double>N;
  uniform_real_distribution<double>U;
  double t0=now();
  struct B {
    double J,um,ux;
    V y;
  };
  vector<B>best;
  int ns=0,bad=0;
  while (now()-t0<sec) {
    double rho=.5+.4*U(g),rl=.4+.6*U(g);
    V y(f.N,0.);
    for (int k=0;k<K;k++)
      for (int a=0;a<f.dim[k];a++)
        if (fr[f.off[k]+a])
          y[f.off[k]+a]=N(g)*pow(rho,a)*pow(rl,f.ls[k]);
    double s=cap*(.4+.6*U(g))/f.umax(y);
    for (auto&v:y)
      v*=s;
    ns++;
    V gr,dir;
    double J=eval(y,&gr);
    if (!isfinite(J)) {
      bad++;
      continue;
    }
    dir=gr;
    double st=.2;
    int fl=0;
    for (int it=0;it<120&&now()-t0<sec;it++) {
      double q=nrm(y),gd=0,dn=nrm(dir);
      for (int k=0;k<f.N;k++)
        gd+=gr[k]*dir[k];
      if (gd<=0) {
        dir=gr;
        dn=nrm(dir);
      }
      if (dn*q<1e-4)
        break;
      bool ok=false;
      V y1(f.N);
      double J1=0;
      for (int ls=0;ls<6;ls++) {
        for (int k=0;k<f.N;k++)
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
      for (int k=0;k<f.N;k++) {
        a+=gr[k]*(gr[k]-g0[k]);
        b+=g0[k]*g0[k];
      }
      double be=max(0.,a/b);
      for (int k=0;k<f.N;k++)
        dir[k]=gr[k]+be*dir[k];
      if (dJ<5e-4) {
        if (++fl>3)
          break;
      } else
        fl=0;
    }
    if (isfinite(J))
      best.push_back({J,f.umax(y),R.umx,y});
  }
  if (best.empty()) {
    printf("T=%g cap %g: no resolved run (%d starts)\n",T,cap,ns);
    return 0;
  }
  sort(best.begin(),best.end(),[](const B&a,const B&b){return a.J>b.J;});
  V z,c=up(best[0].y);
  R2.fwd(c,z,false);
  double J2=lq(F,z,nullptr)-lq(F,c,nullptr);
  double pl[3]={0,0,0};
  for (int k=0;k<K;k++) {
    double e=0;
    for (int a=0;a<f.dim[k];a++)
      e+=pow(best[0].y[f.off[k]+a],2);
    pl[min(f.ls[k],2)]+=e;
  }
  double tt=pl[0]+pl[1]+pl[2];
  printf("T=%.1f cap %.1f n=%d L=%d nc=%d L0=%d par=%d: %d starts (%d unresolved); best gain %.4f, at higher resolution %.4f; next %.4f %.4f; ratio to e^(-T/3) %.3f; |u0| %.2f, path max %.2f; share l=0/1/2+ %.2f %.2f %.2f\n",T,cap,n,L,nc,L0,par,ns,bad,exp(best[0].J),exp(J2),exp(best[min<int>(1,best.size()-1)].J),exp(best[min<int>(2,best.size()-1)].J),exp(best[0].J+T/3),best[0].um,best[0].ux,pl[0]/tt,pl[1]/tt,pl[2]/tt);
  FILE*o=fopen(av[9],"a");
  for (int i=0;i<2&&i<(int)best.size();i++) {
    fprintf(o,"%g %d %d %d",T,n,L,par);
    for (double v:best[i].y)
      fprintf(o," %.12g",v);
    fprintf(o,"\n");
  }
  fclose(o);
}
