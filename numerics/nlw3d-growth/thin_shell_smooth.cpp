// Growth |w_X(1,N)| / sup|w_X(.,0)| from SMOOTH data: w_X(.,0) in the first nc Legendre modes on [0,1].
//   thin_shell_smooth nc gridpoints cfl seconds_per_N seed N1 N2 ...    (each N is warm-started from the previous one)
//   thin_shell_smooth nc gridpoints cfl -1 seed N                      (gradient check)
#include "thin_shell_flow.hpp"
int main(int ac,char**av) {
  if (getenv("PWR"))
    PW=atoi(getenv("PWR"));
  int nc=atoi(av[1]),n=atoi(av[2]);
  double cfl=atof(av[3]),sec=atof(av[4]);
  int seed=atoi(av[5]);
  mt19937_64 g(seed);
  normal_distribution<double>G;
  uniform_real_distribution<double>U;
  vector<V>warm;
  for (int q=6;q<ac;q++) {
    double N=atof(av[q]);
    S1 f(n,N,cfl);
    auto basis=[&](const S1&F,vector<V>&B) {
      B.assign(nc,V(F.n+1));
      for (int i=0;i<=F.n;i++) {
        double t=2*F.X[i]-1,p0=1,p1=t;
        for (int k=0;k<nc;k++) {
          double v=k==0?1:k==1?t:0;
          if (k>=2) {
            v=((2*k-1)*t*p1-(k-1)*p0)/k;
            p0=p1;
            p1=v;
          }
          B[k][i]=v;
        }
      }
    };
    vector<V>B;
    basis(f,B);
    auto build=[&](const vector<V>&B,const V&c,int nn) {
      V m(nn+1,0.);
      for (int k=0;k<nc;k++)
        for (int i=0;i<=nn;i++)
          m[i]+=c[k]*B[k][i];
      return m;
    };
    const double Q=40;
    auto sup=[&](const V&m) {
      double s=0;
      for (double t:m)
        s=max(s,fabs(t));
      return s;
    };
    auto lq=[&](const V&m,V*gr) {
      double mx=sup(m),s=0;
      for (int i=1;i<=n;i++)
        s+=.5*f.h[i]*(pow(fabs(m[i])/mx,Q)+pow(fabs(m[i-1])/mx,Q));
      if (gr) {
        gr->assign(n+1,0.);
        for (int i=0;i<=n;i++) {
          double wt=.5*((i?f.h[i]:0)+(i<n?f.h[i+1]:0));
          (*gr)[i]=wt*pow(fabs(m[i])/mx,Q-1)*(m[i]>0?1:-1)/(s*mx);
        }
      }
      return log(mx)+log(s)/Q;
    };
    auto eval=[&](V&c,V*gc)->double {
      V m=build(B,c,n);
      double s=sup(m);
      for (auto&v:c)
        v/=s;
      for (auto&v:m)
        v/=s;
      double M1=f.fwd(m,gc!=nullptr);
      if (!isfinite(M1))
        return -INFINITY;
      V gq;
      double J=log(fabs(M1))-lq(m,gc?&gq:nullptr);
      if (gc) {
        V K;
        f.adj(K);
        V gn(n+1);
        for (int i=0;i<=n;i++) {
          double wt=.5*((i?f.h[i]:0)+(i<n?f.h[i+1]:0));
          gn[i]=wt*K[i]/M1-gq[i];
        }
        gn[n]+=1/M1;
        gc->assign(nc,0.);
        for (int k=0;k<nc;k++)
          for (int i=0;i<=n;i++)
            (*gc)[k]+=B[k][i]*gn[i];
      }
      return J;
    };
    if (sec<0) {
      V c(nc),gc;
      for (int k=0;k<nc;k++)
        c[k]=G(g)*pow(.8,k);
      eval(c,&gc);
      double J0=eval(c,&gc);
      (void)J0;
      for (int k:{0,2,nc-1}) {
        double e=1e-6;
        V a=c,b=c;
        a[k]+=e;
        b[k]-=e;
        printf("gradient k=%d adjoint %.6f difference %.6f\n",k,gc[k],(eval(a,nullptr)-eval(b,nullptr))/(2*e));
      }
      return 0;
    }
    struct R {
      double J;
      V c;
    };
    vector<R>best;
    double t0=now();
    int ns=0;
    while (now()-t0<sec) {
      V c(nc);
      if (ns<(int)warm.size())
        c=warm[ns];
      else if (!warm.empty()&&ns%2) {
        c=warm[(int)(U(g)*warm.size())];
        double r=.3*U(g);
        for (auto&v:c)
          v+=r*G(g)*.3;
      } else {
        double rho=.55+.45*U(g);
        for (int k=0;k<nc;k++)
          c[k]=G(g)*pow(rho,k);
      }
      ns++;
      V gr,dir;
      double J=eval(c,&gr);
      if (!isfinite(J))
        continue;
      dir=gr;
      double st=.05;
      for (int it=0;it<300&&now()-t0<sec;it++) {
        double gd=0,dn=0,cn=0;
        for (int k=0;k<nc;k++) {
          gd+=gr[k]*dir[k];
          dn+=dir[k]*dir[k];
          cn+=c[k]*c[k];
        }
        if (gd<=0) {
          dir=gr;
          dn=0;
          for (double v:gr)
            dn+=v*v;
        }
        dn=sqrt(dn);
        cn=sqrt(cn);
        if (dn*cn<1e-5)
          break;
        bool ok=false;
        V c1(nc);
        double J1=0;
        for (int ls=0;ls<9;ls++) {
          for (int k=0;k<nc;k++)
            c1[k]=c[k]+st*cn*dir[k]/dn;
          J1=eval(c1,nullptr);
          if (J1>J+1e-7) {
            ok=true;
            break;
          }
          st/=3;
        }
        if (!ok)
          break;
        st=min(.3,st*1.8);
        double Jo=J;
        V g1;
        J=eval(c1,&g1);
        double nu=0,de=0;
        for (int k=0;k<nc;k++) {
          nu+=g1[k]*(g1[k]-gr[k]);
          de+=gr[k]*gr[k];
        }
        double be=max(0.,nu/de);
        for (int k=0;k<nc;k++)
          dir[k]=g1[k]+be*dir[k];
        gr=g1;
        c=c1;
        if (J-Jo<1e-6)
          break;
      }
      best.push_back({J,c});
    }
    if (best.empty()) {
      printf("none\n");
      continue;
    }
    auto tr=[&](const V&c) {
      S1 F(2*n,N,cfl/3);
      vector<V>B2;
      basis(F,B2);
      V m=build(B2,c,2*n);
      double s=sup(m);
      for (auto&v:m)
        v/=s;
      return fabs(F.fwd(m,false));
    };
    auto ro=[&](const V&c) {
      V m=build(B,c,n);
      double s=sup(m);
      for (auto&v:m)
        v/=s;
      return fabs(f.fwd(m,false));
    };
    sort(best.begin(),best.end(),[](const R&a,const R&b){return a.J>b.J;});
    printf("p=%d nc=%d N=%.0e: %d starts; growth %.3f (finer %.3f), next",PW,nc,N,ns,ro(best[0].c),tr(best[0].c));
    for (int i=1;i<5&&i<(int)best.size();i++)
      printf(" %.3f",ro(best[i].c));
    printf(" | N^need %.2f\n",pow(N,2./((PW-1)*(PW-2))));
    fflush(stdout);
    warm.clear();
    for (int i=0;i<4&&i<(int)best.size();i++)
      warm.push_back(best[i].c);
  }
}
