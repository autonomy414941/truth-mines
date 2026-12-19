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
void atlas(int db,const nmod_poly_t mod,int kind){
 fq_nmod_ctx_init_modulus(Kbase,mod,"v");
 {
 F alpha,o(1),z,e;
 fq_nmod_gen(alpha.x,Kbase);if(db==1)alpha=F(-long(nmod_poly_get_coeff_ui(mod,0)));
 e=(kind==2)?o:alpha;
 if(!e.zero()&&(kind==2||!(e==o))){
 vector<F> cs;
 if(kind!=1)cs.push_back(e);else{
  fq_nmod_poly_t J;fq_nmod_poly_init(J,Kbase);F neg(-3);fq_nmod_poly_set_coeff(J,0,neg.x,Kbase);fq_nmod_poly_set_coeff(J,2,o.x,Kbase);
  fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F v;fq_nmod_poly_factor(W,v.x,J,Kbase);
  for(int i=0;i<W->num;i++)if(fq_nmod_poly_degree(W->poly+i,Kbase)==1){F g,j;fq_nmod_poly_get_coeff(g.x,W->poly+i,0,Kbase);acc(j,g,-1);F c=e;add(c,mul(j,sub(o,e)));cs.push_back(c);}
  if(cs.empty())cout<<"eta extension "<<db<<endl;
  fq_nmod_poly_factor_clear(W,Kbase);fq_nmod_poly_clear(J,Kbase);
 }
 for(auto &c:cs){
  F q2;acc(q2,fp(c,3),-5);acc(q2,mul(e,fp(c,2)),-4);acc(q2,c,-4);acc(q2,mul(c,e),8);
  F q3(8);acc(q3,e,3);F q4;acc(q4,e,-2);
  F p1(-3);add(p1,q4);add(p1,q3);add(p1,q2);
  F Dm(-15);acc(Dm,q4,4);acc(Dm,q3,3);acc(Dm,q2,2);
  auto C=[&](const F&x){F v=sub(x,o);acc(v,sub(fp(x,12),o),-8);return v;};
  auto T=[&](const F&x){F v;acc(v,fp(x,5),-3);add(v,mul(q4,fp(x,4)));add(v,mul(q3,fp(x,3)));add(v,mul(q2,fp(x,2)));acc(v,p1,-1);acc(v,mul(Dm,sub(fp(x,12),o)),-8);return v;};
  auto emit=[&](const F&b){
   F q1;acc(q1,fp(b,4),3);acc(q1,mul(e,fp(b,3)),7);F k(1);acc(k,e,-2);add(q1,mul(k,fp(b,2)));acc(q1,mul(q2,b),10);
   F K;acc(K,sub(Dm,sub(z,q1)),-8);if(K.zero())return;
   F q0=sub(sub(sub(z,K),p1),q1);
   assert((b.zero()||sub(T(b),sub(z,mul(C(b),q1))).zero()) && (c.zero()||sub(T(c),sub(z,mul(C(c),q1))).zero()) && sub(T(e),sub(z,mul(C(e),q1))).zero());
   cout<<"CASE "<<db<<" "<<q0.zero();for(int i=0;i<=db;i++)cout<<" "<<nmod_poly_get_coeff_ui(mod,i);
   for(auto &v:{b,c,e,K,q0})for(int i=0;i<db;i++)cout<<" "<<nmod_poly_get_coeff_ui(v.x,i);
   cout<<endl;
  };
  if(kind==2){emit(alpha);continue;}
  fq_nmod_poly_t P,H,J,Tp,Cp;
  for(auto *X:{P,H,J,Tp,Cp})fq_nmod_poly_init(X,Kbase);
  F y(3);fq_nmod_poly_set_coeff(P,4,y.x,Kbase);
  y=F();acc(y,e,7);fq_nmod_poly_set_coeff(P,3,y.x,Kbase);
  y=o;acc(y,e,-2);fq_nmod_poly_set_coeff(P,2,y.x,Kbase);
  y=F();acc(y,q2,10);fq_nmod_poly_set_coeff(P,1,y.x,Kbase);
  y=F(-8);fq_nmod_poly_set_coeff(Cp,12,y.x,Kbase);y=F(7);fq_nmod_poly_set_coeff(Cp,0,y.x,Kbase);fq_nmod_poly_set_coeff(Cp,1,o.x,Kbase);
  y=F();acc(y,Dm,-8);fq_nmod_poly_set_coeff(Tp,12,y.x,Kbase);
  y=sub(z,p1);acc(y,Dm,8);fq_nmod_poly_set_coeff(Tp,0,y.x,Kbase);
  fq_nmod_poly_set_coeff(Tp,2,q2.x,Kbase);fq_nmod_poly_set_coeff(Tp,3,q3.x,Kbase);fq_nmod_poly_set_coeff(Tp,4,q4.x,Kbase);y=F(-3);fq_nmod_poly_set_coeff(Tp,5,y.x,Kbase);
  fq_nmod_poly_mul(H,P,Cp,Kbase);fq_nmod_poly_add(H,H,Tp,Kbase);fq_nmod_poly_shift_left(H,H,1,Kbase);
  for(auto &y:{e,c})if(!y.zero()&&!(y==o)){
   F t=C(y),v=T(y);fq_nmod_poly_scalar_mul_fq_nmod(J,P,t.x,Kbase);fq_nmod_poly_set_coeff(J,0,v.x,Kbase);fq_nmod_poly_gcd(H,H,J,Kbase);
  }
  fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F v;fq_nmod_poly_factor(W,v.x,H,Kbase);
  for(int i=0;i<W->num;i++)if(fq_nmod_poly_degree(W->poly+i,Kbase)==1){F b,g;fq_nmod_poly_get_coeff(g.x,W->poly+i,0,Kbase);acc(b,g,-1);emit(b);}else cout<<"b extension "<<db<<" "<<fq_nmod_poly_degree(W->poly+i,Kbase)<<endl;
  fq_nmod_poly_factor_clear(W,Kbase);for(auto *X:{P,H,J,Tp,Cp})fq_nmod_poly_clear(X,Kbase);
 }
 }
 }
 fq_nmod_ctx_clear(Kbase);
}
int main(){int kind,k;while(cin>>kind>>k){nmod_poly_t mod;nmod_poly_init(mod,19);for(int i=0;i<=k;i++){int a;cin>>a;nmod_poly_set_coeff_ui(mod,i,a);}atlas(k,mod,kind);nmod_poly_clear(mod);}}
