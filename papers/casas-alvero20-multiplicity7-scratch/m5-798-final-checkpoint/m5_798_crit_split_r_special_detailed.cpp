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
void atlas(int db,const nmod_poly_t mod,int mode){
 fq_nmod_ctx_init_modulus(Kbase,mod,"v");
 {
 F alpha,d(mode),z,o(1);fq_nmod_gen(alpha.x,Kbase);if(db==1)alpha=F(-long(nmod_poly_get_coeff_ui(mod,0)));
 vector<F> cs;
 if(mode<2)cs.push_back(alpha);else d=alpha;
 F q3;acc(q3,fp(d,2),8);acc(q3,d,3);
 auto C=[&](const F&x){F y=sub(x,o);acc(y,sub(fp(x,12),o),-8);return y;};
 auto p0=[&](const F&x){F y;acc(y,fp(x,5),-3);acc(y,fp(x,4),-2);add(y,mul(q3,fp(x,3)));return y;};
 F p10=sub(q3,F(5)),D0(-23);acc(D0,q3,3);
 if(mode>=2){
  assert(!d.zero()&&!(d==o)&&C(d).zero());
  F D2=fp(sub(d,o),2),S=sub(p0(d),p10);acc(S,mul(D0,sub(fp(d,12),o)),-8);
  fq_nmod_poly_t Q;fq_nmod_poly_init(Q,Kbase);fq_nmod_poly_set_coeff(Q,0,S.x,Kbase);
  F y;acc(y,d,8);acc(y,fp(d,2),-4);y=mul(y,D2);fq_nmod_poly_set_coeff(Q,1,y.x,Kbase);
  y=F();acc(y,D2,-4);fq_nmod_poly_set_coeff(Q,2,y.x,Kbase);
  y=F();acc(y,D2,-5);fq_nmod_poly_set_coeff(Q,3,y.x,Kbase);
  fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F v;fq_nmod_poly_factor(W,v.x,Q,Kbase);
  for(int i=0;i<W->num;i++)if(fq_nmod_poly_degree(W->poly+i,Kbase)==1){F c,g;fq_nmod_poly_get_coeff(g.x,W->poly+i,0,Kbase);acc(c,g,-1);cs.push_back(c);}
  else {
 int h=fq_nmod_poly_degree(W->poly+i,Kbase);cout<<"CEXT "<<db<<" "<<h;
 for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
 for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(d.x,j);
 for(int i0=0;i0<=h;i0++){F u;fq_nmod_poly_get_coeff(u.x,W->poly+i,i0,Kbase);for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(u.x,j);}cout<<endl;
}
  fq_nmod_poly_factor_clear(W,Kbase);fq_nmod_poly_clear(Q,Kbase);
 }
 for(auto &c:cs){
  F q2;acc(q2,fp(c,3),-5);acc(q2,fp(c,2),-4);acc(q2,mul(c,fp(d,2)),-4);acc(q2,mul(c,d),8);
  F p1=p10;add(p1,q2);F Dm=D0;acc(Dm,q2,2);
  auto T=[&](const F&x){F y=p0(x);add(y,mul(q2,fp(x,2)));acc(y,p1,-1);acc(y,mul(Dm,sub(fp(x,12),o)),-8);return y;};
  fq_nmod_poly_t P,H,J,Tp,Cp;
  for(auto *X:{P,H,J,Tp,Cp})fq_nmod_poly_init(X,Kbase);
  F y(3);fq_nmod_poly_set_coeff(P,4,y.x,Kbase);y=F(7);fq_nmod_poly_set_coeff(P,3,y.x,Kbase);
  y=fp(d,2);acc(y,d,-2);fq_nmod_poly_set_coeff(P,2,y.x,Kbase);
  y=F();acc(y,q2,10);fq_nmod_poly_set_coeff(P,1,y.x,Kbase);
  y=F(-8);fq_nmod_poly_set_coeff(Cp,12,y.x,Kbase);y=F(7);fq_nmod_poly_set_coeff(Cp,0,y.x,Kbase);fq_nmod_poly_set_coeff(Cp,1,o.x,Kbase);
  y=F();acc(y,Dm,-8);fq_nmod_poly_set_coeff(Tp,12,y.x,Kbase);y=sub(z,p1);acc(y,Dm,8);fq_nmod_poly_set_coeff(Tp,0,y.x,Kbase);
  fq_nmod_poly_set_coeff(Tp,2,q2.x,Kbase);fq_nmod_poly_set_coeff(Tp,3,q3.x,Kbase);y=F(-2);fq_nmod_poly_set_coeff(Tp,4,y.x,Kbase);y=F(-3);fq_nmod_poly_set_coeff(Tp,5,y.x,Kbase);
  fq_nmod_poly_mul(H,P,Cp,Kbase);fq_nmod_poly_add(H,H,Tp,Kbase);fq_nmod_poly_shift_left(H,H,1,Kbase);
  if(!c.zero()&&!(c==o)){
   F t=C(c),v=T(c);fq_nmod_poly_scalar_mul_fq_nmod(J,P,t.x,Kbase);fq_nmod_poly_set_coeff(J,0,v.x,Kbase);fq_nmod_poly_gcd(H,H,J,Kbase);
  }
  fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F v;fq_nmod_poly_factor(W,v.x,H,Kbase);
  for(int i=0;i<W->num;i++)if(fq_nmod_poly_degree(W->poly+i,Kbase)==1){
   F b,g;fq_nmod_poly_get_coeff(g.x,W->poly+i,0,Kbase);acc(b,g,-1);
   F q1;fq_nmod_poly_evaluate_fq_nmod(q1.x,P,b.x,Kbase);
   F K;acc(K,sub(Dm,sub(z,q1)),-8);if(K.zero())continue;
   F q0=sub(sub(sub(z,K),q1),p1);auto Q=[&](const F&x){F y=T(x);add(y,mul(C(x),q1));return y;};
   assert((b.zero()||Q(b).zero())&&(c.zero()||Q(c).zero())&&(d.zero()||Q(d).zero()));
   vector<F> us={d};F u(2);acc(u,d,-1);if(!(u==d)&&(u.zero()||Q(u).zero()))us.push_back(u);
   for(auto &u:us){
    cout<<"CASE "<<db<<" "<<q0.zero();for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
    for(auto &v:{b,c,d,u,K,q0})for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(v.x,j);cout<<endl;
   }
  }else {
 int h=fq_nmod_poly_degree(W->poly+i,Kbase);
 cout<<"BEXT "<<db<<" "<<h;
 assert(db==1);
 for(auto &u:{c,d})cout<<" "<<nmod_poly_get_coeff_ui(u.x,0);
 for(int j=0;j<=h;j++){F u;fq_nmod_poly_get_coeff(u.x,W->poly+i,j,Kbase);cout<<" "<<nmod_poly_get_coeff_ui(u.x,0);}cout<<endl;
}
  fq_nmod_poly_factor_clear(W,Kbase);for(auto *X:{P,H,J,Tp,Cp})fq_nmod_poly_clear(X,Kbase);
 }
 }
 fq_nmod_ctx_clear(Kbase);
}
int main(){int mode,k;while(cin>>mode>>k){nmod_poly_t q;nmod_poly_init(q,19);for(int j=0;j<=k;j++){int w;cin>>w;nmod_poly_set_coeff_ui(q,j,w);}atlas(k,q,mode);nmod_poly_clear(q);}}
