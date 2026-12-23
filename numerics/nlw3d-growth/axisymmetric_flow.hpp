// Axisymmetric flow of u_tt - Lap u + u^7 = 0 in d = 3 on outgoing cones V = const, self-similar variables.
//  u = V^(-1/3) uh(x,mu,tau), uh = sum_l (1-x)^l v_l(x) Y_l(mu), M_l = (1-x) v_l' - (l+1) v_l  (so that V^(1/3) d_U (r u) ~ sum (1-x)^l M_l Y_l)
//  d_tau M_l = -(x d_x + 1/3) M_l + l (x d_x + l + 1) v_l + (1/4)(1-x)^(1-l) (uh^7)_l
#include "radial_flow.hpp"
struct Axi {
  int n,L,nq,nm,N;
  V xq,wq,mu,wm;
  vector<int> off,dim;
  vector<Mat> phi,Lin,Li,U,W;
  Mat Y;
  double al=1./3;
  // par: 0 all l, 1 even l only, 2 odd l only
  vector<int> ls;
  Axi(int n,int L,int par=0,int nmu=0):n(n),L(L) {
    for (int l=0;l<=L;l++)
      if (par==0||(par==1&&l%2==0)||(par==2&&l%2==1))
        ls.push_back(l);
    nq=2*n+8;
    gauss(nq,xq,wq);
    nm=nmu?nmu:4*L+2;
    V xm;
    gauss(nm,xm,wm);
    mu.resize(nm);
    for (int j=0;j<nm;j++)
      mu[j]=2*xm[j]-1;
    int K=ls.size();
    Y=Mat(K,nm);
    for (int j=0;j<nm;j++) {
      V a(L+1),b(L+1);
      legendre(L+1,xm[j],a.data(),b.data());
      for (int k=0;k<K;k++)
        Y(k,j)=a[ls[k]];
    }
    N=0;
    for (int k=0;k<K;k++) {
      int l=ls[k],m=max(4,n-l);
      off.push_back(N);
      dim.push_back(m);
      N+=m;
      // orthonormal polynomials for the weight (1-x)^(2l) by the Stieltjes procedure on the quadrature nodes, with derivatives
      Mat P(nq,m),D(nq,m);
      V w(nq);
      double s=0;
      for (int i=0;i<nq;i++) {
        w[i]=wq[i]*pow(1-xq[i],2*l);
        s+=w[i];
      }
      for (int i=0;i<nq;i++) {
        P(i,0)=1/sqrt(s);
        D(i,0)=0;
      }
      double be=0;
      for (int q=1;q<m;q++) {
        double a=0;
        for (int i=0;i<nq;i++)
          a+=w[i]*xq[i]*P(i,q-1)*P(i,q-1);
        double t=0;
        for (int i=0;i<nq;i++) {
          P(i,q)=(xq[i]-a)*P(i,q-1)-(q>1?be*P(i,q-2):0);
          D(i,q)=P(i,q-1)+(xq[i]-a)*D(i,q-1)-(q>1?be*D(i,q-2):0);
          t+=w[i]*P(i,q)*P(i,q);
        }
        be=sqrt(t);
        for (int i=0;i<nq;i++) {
          P(i,q)/=be;
          D(i,q)/=be;
        }
      }
      Mat A(m,m),X(m,m);
      for (int a=0;a<m;a++)
        for (int b=0;b<m;b++) {
          double s1=0,s2=0;
          for (int i=0;i<nq;i++) {
            s1+=w[i]*P(i,a)*((1-xq[i])*D(i,b)-(l+1)*P(i,b));
            s2+=w[i]*P(i,a)*xq[i]*D(i,b);
          }
          A(a,b)=s1;
          X(a,b)=s2;
        }
      Mat I=eye(m);
      solve(A,I);
      Mat Z=X;
      for (int a=0;a<m;a++)
        Z(a,a)+=l+1;
      Mat ZI=Z*I,Ln(m,m);
      for (int a=0;a<m;a++)
        for (int b=0;b<m;b++)
          Ln(a,b)=-X(a,b)-(a==b?al:0)+l*ZI(a,b);
      Mat P1(nq,m),W1(m,nq);
      for (int i=0;i<nq;i++)
        for (int a=0;a<m;a++) {
          P1(i,a)=P(i,a)*pow(1-xq[i],l);
          W1(a,i)=.25*wq[i]*pow(1-xq[i],l+1)*P(i,a);
        }
      phi.push_back(P1);
      Lin.push_back(Ln);
      Li.push_back(I);
      U.push_back(P1*I);
      W.push_back(W1);
    }
  }
  static void mv(const Mat&A,const double*x,double*y) {
    for (int i=0;i<A.r;i++) {
      const double*a=&A.a[(size_t)i*A.c];
      double s=0;
      for (int j=0;j<A.c;j++)
        s+=a[j]*x[j];
      y[i]=s;
    }
  }
  static void mtv(const Mat&A,const double*x,double*__restrict y) {
    fill(y,y+A.c,0.);
    for (int i=0;i<A.r;i++) {
      const double*__restrict a=&A.a[(size_t)i*A.c];
      double t=x[i];
      for (int j=0;j<A.c;j++)
        y[j]+=t*a[j];
    }
  }
  // values on the (x,mu) grid from coefficients, with B = U (field) or phi (m itself)
  void val(const vector<Mat>&B,const V&c,V&g)const {
    int K=ls.size();
    V t(nq);
    g.assign((size_t)nq*nm,0.);
    for (int k=0;k<K;k++) {
      mv(B[k],&c[off[k]],t.data());
      for (int i=0;i<nq;i++) {
        double*__restrict o=&g[(size_t)i*nm];
        const double*__restrict y=&Y.a[(size_t)k*nm];
        double s=t[i];
        for (int j=0;j<nm;j++)
          o[j]+=s*y[j];
      }
    }
  }
  void valT(const vector<Mat>&B,const V&g,V&c)const {
    int K=ls.size();
    V t(nq);
    c.resize(N);
    for (int k=0;k<K;k++) {
      for (int i=0;i<nq;i++) {
        const double*__restrict o=&g[(size_t)i*nm];
        const double*__restrict y=&Y.a[(size_t)k*nm];
        double s=0;
        for (int j=0;j<nm;j++)
          s+=o[j]*y[j];
        t[i]=s;
      }
      mtv(B[k],t.data(),&c[off[k]]);
    }
  }
  void proj(const V&g,V&c)const {
    int K=ls.size();
    V t(nq);
    c.resize(N);
    for (int k=0;k<K;k++) {
      for (int i=0;i<nq;i++) {
        const double*__restrict o=&g[(size_t)i*nm];
        double s=0;
        for (int j=0;j<nm;j++)
          s+=wm[j]*o[j]*Y(k,j);
        t[i]=s;
      }
      mv(W[k],t.data(),&c[off[k]]);
    }
  }
  void projT(const V&c,V&g)const {
    int K=ls.size();
    V t(nq);
    g.assign((size_t)nq*nm,0.);
    for (int k=0;k<K;k++) {
      mtv(W[k],&c[off[k]],t.data());
      for (int i=0;i<nq;i++) {
        double*__restrict o=&g[(size_t)i*nm];
        double s=t[i];
        for (int j=0;j<nm;j++)
          o[j]+=s*wm[j]*Y(k,j);
      }
    }
  }
  double umax(const V&c)const {
    V g;
    val(U,c,g);
    double m=0;
    for (double v:g)
      m=max(m,fabs(v));
    return m;
  }
};
struct ARun {
  Axi&f;
  int N;
  double T,cfl;
  int seg;
  vector<V> us;
  vector<vector<Mat>> E;
  vector<double> dts;
  vector<int> cnt;
  double umx=0;
  V g,h;
  double sgn=1;
  ARun(Axi&f,double T,double cfl):f(f),N(f.N),T(T),cfl(cfl) {
    seg=max(4,(int)ceil(T/.08));
  }
  void nl(const V&a,V&k,bool sv) {
    f.val(f.U,a,g);
    h.resize(g.size());
    for (size_t i=0;i<g.size();i++) {
      double s=g[i]*g[i];
      h[i]=sgn*g[i]*s*s*s;
    }
    f.proj(h,k);
    if (sv)
      us.push_back(g);
  }
  void nlT(const V&u,const V&k,V&o) {
    f.projT(k,h);
    for (size_t i=0;i<u.size();i++) {
      double s=u[i]*u[i];
      h[i]*=sgn*7*s*s*s;
    }
    f.valT(f.U,h,o);
  }
  void em(const vector<Mat>&E1,const V&x,V&y) {
    y.resize(N);
    for (size_t k=0;k<f.ls.size();k++)
      Axi::mv(E1[k],&x[f.off[k]],&y[f.off[k]]);
  }
  void emT(const vector<Mat>&E1,const V&x,V&y) {
    y.resize(N);
    for (size_t k=0;k<f.ls.size();k++)
      Axi::mtv(E1[k],&x[f.off[k]],&y[f.off[k]]);
  }
  bool fwd(V m,V&out,bool sv) {
    us.clear();
    E.clear();
    dts.clear();
    cnt.clear();
    umx=0;
    double pm=f.umax(m);
    V k1,k2,k3,k4,e,ek,a(N),t(N);
    for (int s=0;s<seg;s++) {
      double um=f.umax(m);
      if (!isfinite(um)||um>14)
        return false;
      umx=max(umx,um);
      double ur=max(um,pm);
      pm=um;
      int ns=(int)ceil(T/seg*max(1.,ur*ur*ur)*1.15/cfl)+1;
      double dt=T/seg/ns;
      vector<Mat>E1;
      for (auto&l:f.Lin)
        E1.push_back(expmT(l,dt/2));
      for (int q=0;q<ns;q++) {
        nl(m,k1,sv);
        em(E1,m,e);
        em(E1,k1,ek);
        for (int i=0;i<N;i++)
          a[i]=e[i]+.5*dt*ek[i];
        nl(a,k2,sv);
        for (int i=0;i<N;i++)
          a[i]=e[i]+.5*dt*k2[i];
        nl(a,k3,sv);
        for (int i=0;i<N;i++)
          t[i]=e[i]+dt*k3[i];
        em(E1,t,a);
        nl(a,k4,sv);
        for (int i=0;i<N;i++)
          t[i]=e[i]+dt/6*ek[i]+dt/3*(k2[i]+k3[i]);
        em(E1,t,m);
        for (int i=0;i<N;i++)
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
  void bwd(V l,V&out) {
    size_t p=us.size();
    V t,k4(N),e(N),ek(N),k2(N),k3(N),a,s,b;
    for (int j=(int)E.size()-1;j>=0;j--) {
      double dt=dts[j];
      auto&E1=E[j];
      for (int c=0;c<cnt[j];c++) {
        p-=4;
        for (int i=0;i<N;i++)
          k4[i]=dt/6*l[i];
        emT(E1,l,t);
        for (int i=0;i<N;i++) {
          e[i]=t[i];
          ek[i]=dt/6*t[i];
          k2[i]=k3[i]=dt/3*t[i];
        }
        nlT(us[p+3],k4,a);
        emT(E1,a,s);
        for (int i=0;i<N;i++) {
          e[i]+=s[i];
          k3[i]+=dt*s[i];
        }
        nlT(us[p+2],k3,a);
        for (int i=0;i<N;i++) {
          e[i]+=a[i];
          k2[i]+=.5*dt*a[i];
        }
        nlT(us[p+1],k2,a);
        for (int i=0;i<N;i++) {
          e[i]+=a[i];
          ek[i]+=.5*dt*a[i];
        }
        emT(E1,ek,s);
        nlT(us[p],s,b);
        emT(E1,e,l);
        for (int i=0;i<N;i++)
          l[i]+=b[i];
      }
    }
    out=l;
  }
};
