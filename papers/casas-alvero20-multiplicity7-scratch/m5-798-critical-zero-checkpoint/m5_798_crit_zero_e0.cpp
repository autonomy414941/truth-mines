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
void atlas(int db,const nmod_poly_t mod,int C,int D) {
 fq_nmod_ctx_init_modulus(Kbase,mod,"v");
 {
 F alpha,c(C),d(D),o(1),z;fq_nmod_gen(alpha.x,Kbase);if(db==1)alpha=F(-long(nmod_poly_get_coeff_ui(mod,0)));
 if(C<0){c=alpha;d=o;}
 F q2;acc(q2,fp(c,3),-5);acc(q2,mul(c,fp(d,2)),-4);
 F q3;acc(q3,fp(d,2),8);
 auto psi=[&](const F&x){F y;acc(y,fp(x,5),-3);add(y,mul(q3,fp(x,3)));add(y,mul(q2,fp(x,2)));return y;};
 F p1=psi(o);
 auto emit=[&](const F&b){
  F q1;acc(q1,fp(b,4),3);add(q1,mul(fp(d,2),fp(b,2)));acc(q1,mul(q2,b),10);
  F K=sub(sub(z,q1),p1);if(K.zero())return;
  auto Q=[&](const F&x){F y=mul(K,fp(x,12));add(y,psi(x));add(y,mul(q1,x));return y;};
  assert(Q(b).zero()&&Q(c).zero()&&Q(d).zero());
  F rd=sub(z,d);vector<F> us={d};if(!(rd==d)&&Q(rd).zero())us.push_back(rd);
  for(auto &u:us){cout<<"CASE "<<db;for(int i=0;i<=db;i++)cout<<" "<<nmod_poly_get_coeff_ui(mod,i);
   for(auto &x:{b,c,d,u,K,q1})for(int i=0;i<db;i++)cout<<" "<<nmod_poly_get_coeff_ui(x.x,i);cout<<endl;
  }
 };
 if(C>=0){emit(alpha);}
 else if(!c.zero()&&!(c==o)){
  fq_nmod_poly_t P,Q,U,V,G;for(auto *A:{P,Q,U,V,G})fq_nmod_poly_init(A,Kbase);
  // P = q1(b); Q = b * Q(b) (Q(0)=0, so b is harmless).
  F y(3);fq_nmod_poly_set_coeff(P,4,y.x,Kbase);y=fp(d,2);fq_nmod_poly_set_coeff(P,2,y.x,Kbase);
  y=F();acc(y,q2,10);fq_nmod_poly_set_coeff(P,1,y.x,Kbase);
  F A=sub(c,fp(c,12)),B=sub(mul(p1,fp(c,12)),psi(c));
  if(!A.zero()){F g=mul(B,inv(A));fq_nmod_poly_set(U,P,Kbase);acc(g,g,-2);fq_nmod_poly_set_coeff(U,0,g.x,Kbase);}
  else if(!B.zero()){fq_nmod_poly_one(U,Kbase);}
  fq_nmod_poly_set_coeff(V,1,o.x,Kbase);y=F(-1);fq_nmod_poly_set_coeff(V,12,y.x,Kbase);
  fq_nmod_poly_mul(Q,P,V,Kbase);y=sub(z,p1);fq_nmod_poly_set_coeff(G,12,y.x,Kbase);
  y=F(-3);fq_nmod_poly_set_coeff(G,5,y.x,Kbase);
  fq_nmod_poly_set_coeff(G,3,q3.x,Kbase);fq_nmod_poly_set_coeff(G,2,q2.x,Kbase);
  fq_nmod_poly_add(Q,Q,G,Kbase);fq_nmod_poly_gcd(G,Q,U,Kbase);
  fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F w;fq_nmod_poly_factor(W,w.x,G,Kbase);
  for(int i=0;i<W->num;i++)if(fq_nmod_poly_degree(W->poly+i,Kbase)==1){
   F b,r;fq_nmod_poly_get_coeff(r.x,W->poly+i,0,Kbase);acc(b,r,-1);emit(b);
  }else cout<<"extension "<<db<<" "<<fq_nmod_poly_degree(W->poly+i,Kbase)<<endl;
  fq_nmod_poly_factor_clear(W,Kbase);for(auto *A:{P,Q,U,V,G})fq_nmod_poly_clear(A,Kbase);
 }
 }
 fq_nmod_ctx_clear(Kbase);
}
int main(){int C,D,k;while(cin>>C>>D>>k){nmod_poly_t mod;nmod_poly_init(mod,19);for(int i=0;i<=k;i++){int w;cin>>w;nmod_poly_set_coeff_ui(mod,i,w);}atlas(k,mod,C,D);nmod_poly_clear(mod);}}
