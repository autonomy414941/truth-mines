#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mpoly.h>
#include <iostream>
#include <string>
using namespace std;
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <vector>
#include <flint/fq_nmod_mpoly.h>
#include <cassert>
fq_nmod_ctx_t Kbase;
int p(int x){x%=19;return x<0?x+19:x;}
struct F {
 fq_nmod_t x;
 F(){fq_nmod_init(x,Kbase);}
 explicit F(int n):F(){fq_nmod_set_ui(x,p(n),Kbase);}
 F(const F &y):F(){fq_nmod_set(x,y.x,Kbase);}
 F(F&&y):F(){fq_nmod_swap(x,y.x,Kbase);}
 ~F(){fq_nmod_clear(x,Kbase);}
 F& operator=(const F& a){if(this!=&a)fq_nmod_set(x,a.x,Kbase);return *this;}
 F& operator=(F&& a){if(this!=&a)fq_nmod_swap(x,a.x,Kbase);return *this;}
 bool zero()const{return fq_nmod_is_zero(x,Kbase);}
 bool operator==(const F& b)const{return fq_nmod_equal(x,b.x,Kbase);}
};
F mul(const F&a,const F&b){F r;if(!a.zero()&&!b.zero())fq_nmod_mul(r.x,a.x,b.x,Kbase);return r;}
F inv(const F&a){F r;fq_nmod_inv(r.x,a.x,Kbase);return r;}
F fp(const F&a,int k){F r;fq_nmod_pow_ui(r.x,a.x,k,Kbase);return r;}
void add(F&a,const F&b){if(!b.zero())fq_nmod_add(a.x,a.x,b.x,Kbase);}
void acc(F&a,const F&b,int n){if(p(n)&&!b.zero()){F t;fq_nmod_mul_ui(t.x,b.x,p(n),Kbase);add(a,t);}}
F sub(const F&a,const F&b){F c=a;acc(c,b,-1);return c;}
#include <array>
#include <fstream>
vector<array<int,3>> TERMS[3][2];
vector<vector<int>> FACTORS[3];
F delta(const F&x,int n){F a(1),y;for(int i=0;i<n;i++){add(y,a);a=mul(a,x);}return y;}
F A0(const F&x){F y(1);acc(y,delta(x,12),7);return y;}
struct P { fq_nmod_poly_t v; P(){fq_nmod_poly_init(v,Kbase);} ~P(){fq_nmod_poly_clear(v,Kbase);} void s(int i,const F&a){fq_nmod_poly_set_coeff(v,i,a.x,Kbase);} };
void roots(P& p, const auto& f){
 if(fq_nmod_poly_is_zero(p.v,Kbase)){cout<<"ZERO POLY\n";return;}
 fq_nmod_poly_factor_t L;fq_nmod_poly_factor_init(L,Kbase);F l;fq_nmod_poly_factor(L,l.x,p.v,Kbase);
 for(int i=0;i<L->num;i++){int d=fq_nmod_poly_degree(L->poly+i,Kbase);F x;fq_nmod_poly_get_coeff(x.x,L->poly+i,0,Kbase);acc(x,x,-2);f(d,x,L->poly+i);}
 fq_nmod_poly_factor_clear(L,Kbase);
}
void evalpoly(P& p,int n,const auto& fn){ // only nonzero-degree <19, Vandermonde interpolation
 for(int i=0;i<=n;i++){
  F y=fn(F(i));vector<F> a(n+1);a[0]=F(1);int d=0;F den(1);
  for(int j=0;j<=n;j++)if(j!=i){for(int k=++d;k>=0;k--){F z;if(k)z=a[k-1];acc(z,a[k],-j);a[k]=z;}den=mul(den,F(i-j));}
  F s=mul(y,inv(den));for(int k=0;k<=n;k++){F z;fq_nmod_poly_get_coeff(z.x,p.v,k,Kbase);add(z,mul(s,a[k]));p.s(k,z);}
 }
}
void out(const F& a){int n=fq_nmod_ctx_degree(Kbase);for(int i=0;i<n;i++)cout<<" "<<nmod_poly_get_coeff_ui(a.x,i);}

void atlas_inner(int db,const nmod_poly_t mod,int mode,const F& alpha){
 {
 F y=alpha,o(1),z;
 F Ay=A0(y);
 if(!y.zero()&&!(y==o)&&Ay.zero()){
  fq_nmod_poly_t A,B,G,P;for(auto *f:{A,B,G,P})fq_nmod_poly_init(f,Kbase);
  auto B_y=[&](const F&t){
   F c,d,e;if(mode==0){d=y;e=t;}else if(mode==1){c=y;e=t;}else{c=y;d=t;}
   F q4;acc(q4,e,10);F q3;acc(q3,fp(d,2),17);acc(q3,mul(d,e),4);
   F q2;acc(q2,fp(c,3),6);acc(q2,mul(e,fp(c,2)),1);acc(q2,mul(c,fp(d,2)),1);acc(q2,mul(mul(c,d),e),17);
   F K0(180);acc(K0,q2,16);acc(K0,q3,5);acc(K0,q4,6);
   F v=mul(K0,delta(y,12));acc(v,delta(y,5),15);add(v,mul(q4,delta(y,4)));add(v,mul(q3,delta(y,3)));add(v,mul(q2,delta(y,2)));return v;
  };
  F q=B_y(z),l=sub(B_y(o),q);if(q.zero()&&l.zero()){cout<<"iden "<<mode<<" "<<db<<endl;}
  fq_nmod_poly_set_coeff(G,0,q.x,Kbase);fq_nmod_poly_set_coeff(G,mode==2?2:1,l.x,Kbase);
  fq_nmod_poly_factor_t L;fq_nmod_poly_factor_init(L,Kbase);F l0;fq_nmod_poly_factor(L,l0.x,G,Kbase);
  for(int i=0;i<L->num;i++){
   int k=fq_nmod_poly_degree(L->poly+i,Kbase);
   if(k!=1){cout<<"ZEXT "<<mode<<" "<<db<<" "<<k;for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
     for(int j=0;j<=k;j++){F x;fq_nmod_poly_get_coeff(x.x,L->poly+i,j,Kbase);for(int h=0;h<db;h++)cout<<" "<<nmod_poly_get_coeff_ui(x.x,h);}cout<<endl;continue;}
   F t,w;fq_nmod_poly_get_coeff(w.x,L->poly+i,0,Kbase);acc(t,w,-1);
   if(t.zero()||t==o)continue;
   F c,d,e;if(mode==0){d=y;e=t;}else if(mode==1){c=y;e=t;}else {c=y;d=t;}
   F q4;acc(q4,e,10);F q3;acc(q3,fp(d,2),17);acc(q3,mul(d,e),4);
   F q2;acc(q2,fp(c,3),6);acc(q2,mul(e,fp(c,2)),1);acc(q2,mul(c,fp(d,2)),1);acc(q2,mul(mul(c,d),e),17);
   F K0(12*15);acc(K0,q2,16);acc(K0,q3,5);acc(K0,q4,6);
   auto B0=[&](const F&x){F t=mul(K0,delta(x,12));acc(t,delta(x,5),15);add(t,mul(q4,delta(x,4)));add(t,mul(q3,delta(x,3)));add(t,mul(q2,delta(x,2)));return t;};
   F At=A0(t),Bt=B0(t);
   if(At.zero()){
    if(Bt.zero())cout<<"double denominator "<<mode<<" "<<db<<endl;
    continue;
   }
   F q1;acc(q1,mul(Bt,inv(At)),-1);F K=K0;acc(K,q1,7);if(K.zero())continue;
   F q0(-15);for(auto &v:{K,q4,q3,q2,q1})acc(q0,v,-1);
   auto Q=[&](const F&x){F y=q0;add(y,mul(q1,x));add(y,mul(q2,fp(x,2)));add(y,mul(q3,fp(x,3)));add(y,mul(q4,fp(x,4)));acc(y,fp(x,5),15);add(y,mul(K,fp(x,12)));return y;};
   auto D=[&](const F&x){F y=q1;acc(y,mul(q2,x),2);acc(y,mul(q3,fp(x,2)),3);acc(y,mul(q4,fp(x,3)),4);acc(y,fp(x,4),80);acc(y,mul(K,fp(x,11)),12);return y;};
   assert(Q(t).zero()&&Q(y).zero());
   fq_nmod_poly_zero(P,Kbase);fq_nmod_poly_zero(A,Kbase);
   F v=sub(z,q1);fq_nmod_poly_set_coeff(P,0,v.x,Kbase);
   v=F();acc(v,q2,10);fq_nmod_poly_set_coeff(P,1,v.x,Kbase);
   v=F();acc(v,fp(d,2),14);acc(v,mul(d,e),10);fq_nmod_poly_set_coeff(P,2,v.x,Kbase);
   v=F();acc(v,e,3);fq_nmod_poly_set_coeff(P,3,v.x,Kbase);v=F(4);fq_nmod_poly_set_coeff(P,4,v.x,Kbase);
   fq_nmod_poly_set_coeff(A,0,q0.x,Kbase);fq_nmod_poly_set_coeff(A,1,q1.x,Kbase);fq_nmod_poly_set_coeff(A,2,q2.x,Kbase);fq_nmod_poly_set_coeff(A,3,q3.x,Kbase);fq_nmod_poly_set_coeff(A,4,q4.x,Kbase);
   v=F(15);fq_nmod_poly_set_coeff(A,5,v.x,Kbase);fq_nmod_poly_set_coeff(A,12,K.x,Kbase);
   fq_nmod_poly_gcd(P,P,A,Kbase);
   fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F ww;fq_nmod_poly_factor(W,ww.x,P,Kbase);
   for(int j=0;j<W->num;j++){
    int h=fq_nmod_poly_degree(W->poly+j,Kbase);if(h!=1){cout<<"b extension "<<mode<<" "<<db<<" "<<h<<endl;continue;}
    F b,g;fq_nmod_poly_get_coeff(g.x,W->poly+j,0,Kbase);acc(b,g,-1);if(b.zero())continue;assert(Q(b).zero());
    {struct P pa,pb,gg;
     auto U=[&](const F&r){F u;acc(u,e,7);acc(u,r,13);return u;};
     evalpoly(pa,13,[&](const F&x){return mul(x,Q(x));});
     evalpoly(pb,13,[&](const F&x){F u=U(x);return mul(u,Q(u));});
     fq_nmod_poly_gcd(gg.v,pa.v,pb.v,Kbase);
     roots(gg,[&](int k,const F&r,auto f){
      if(k!=1){cout<<"REXT "<<mode<<" "<<db<<" "<<k<<endl;return;}
      F u=U(r),one(1);cout<<"CASE "<<mode<<" "<<db;for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
      for(auto &v:{one,b,c,d,e,u,r,K,q0})out(v);cout<<endl;
     });
    }
   }
   fq_nmod_poly_factor_clear(W,Kbase);
  }
  fq_nmod_poly_factor_clear(L,Kbase);for(auto *f:{A,B,G,P})fq_nmod_poly_clear(f,Kbase);
 }else if(!y.zero()&&!(y==o))cout<<"denominator exception "<<mode<<" "<<db<<endl;
 }
}

void atlas(int db,const nmod_poly_t mod,int mode){
 if(mode!=2||(db!=2&&db!=4))return; int mult=2;
 fmpz_t p;fmpz_init_set_ui(p,19);fq_nmod_ctx_init(Kbase,p,db*mult,"v");fmpz_clear(p);
 {
  struct P p1;for(int j=0;j<=db;j++)p1.s(j,F(nmod_poly_get_coeff_ui(mod,j)));
  bool seen=false;
  roots(p1,[&](int n,const F&x,auto f){
   assert(n==1);if(seen)return;seen=true;
   atlas_inner(db*mult,fq_nmod_ctx_modulus(Kbase),mode,x);
  });
 }fq_nmod_ctx_clear(Kbase);
}

int main(){nmod_poly_t p;nmod_poly_init(p,19);for(int j=0;j<12;j++)nmod_poly_set_coeff_ui(p,j,j==0?8:7);
 nmod_poly_factor_t W;nmod_poly_factor_init(W);nmod_poly_factor(W,p);
 for(int k=0;k<W->num;k++)for(int i=0;i<3;i++)atlas(nmod_poly_degree(W->p+k),W->p+k,i);
}
