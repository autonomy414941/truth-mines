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
#include <array>
#include <fstream>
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
F pref(const F&x,const F&d,const F&c){
 F y;acc(y,fp(x,5),-3);acc(y,fp(x,4),-2);
 F u;acc(u,fp(d,2),8);acc(u,d,3);add(y,mul(u,fp(x,3)));
 u=F();acc(u,fp(c,3),-5);acc(u,fp(c,2),-4);acc(u,mul(c,fp(d,2)),-4);acc(u,mul(c,d),8);add(y,mul(u,fp(x,2)));
 return y;
}
vector<array<int,3>> H;
void atlas(int db,const nmod_poly_t mod) {
 fq_nmod_ctx_init_modulus(Kbase,mod,"v");
 {
 F d,o(1),z;fq_nmod_gen(d.x,Kbase);
 if(db==1)d=F(-long(nmod_poly_get_coeff_ui(mod,0)));
 if(!d.zero()&&!(d==o)){
 fq_nmod_poly_t Pol,BB,G;for(auto *s:{Pol,BB,G})fq_nmod_poly_init(s,Kbase);
 vector<F> cs={z,o,d};
 F w;acc(w,fp(d,3),5);acc(w,fp(d,2),6);acc(w,d,-2);acc(w,o,-5);fq_nmod_poly_set_coeff(BB,0,w.x,Kbase);
 w=fp(d,2);acc(w,d,6);acc(w,o,-5);fq_nmod_poly_set_coeff(BB,1,w.x,Kbase);
 w=F(-9);acc(w,d,-3);fq_nmod_poly_set_coeff(BB,2,w.x,Kbase);
 w=F(-8);fq_nmod_poly_set_coeff(BB,3,w.x,Kbase);
 fq_nmod_poly_t HH;fq_nmod_poly_init(HH,Kbase);
 vector<F> co(100);for(auto h:H)acc(co[h[0]],fp(d,h[1]),h[2]);
 for(int i=0;i<100;i++)fq_nmod_poly_set_coeff(HH,i,co[i].x,Kbase);
 fq_nmod_poly_gcd(BB,BB,HH,Kbase);fq_nmod_poly_clear(HH,Kbase);
 fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F l;fq_nmod_poly_factor(W,l.x,BB,Kbase);
 for(int i=0;i<W->num;i++)if(fq_nmod_poly_degree(W->poly+i,Kbase)==1){
  F c,v;fq_nmod_poly_get_coeff(v.x,W->poly+i,0,Kbase);acc(c,v,-1);
  if(!(c==z)&&!(c==o)&&!(c==d))cs.push_back(c);
 }else cout<<"c extension "<<db<<" "<<fq_nmod_poly_degree(W->poly+i,Kbase)<<endl;
 fq_nmod_poly_factor_clear(W,Kbase);
 for(const auto& c:cs){
  F f1=pref(o,d,c);
  F q1=mul(sub(f1,pref(d,d,c)),inv(sub(d,o)));
  F q0=sub(sub(z,f1),q1);
  auto Q=[&](const F&x){F y=pref(x,d,c);add(y,mul(q1,x));add(y,q0);return y;};
  assert(c.zero()||Q(c).zero());
  fq_nmod_poly_zero(Pol,Kbase);fq_nmod_poly_zero(BB,Kbase);
  F g=sub(z,q1);fq_nmod_poly_set_coeff(Pol,0,g.x,Kbase);
  g=F();acc(g,fp(c,3),7);acc(g,fp(c,2),-2);acc(g,mul(c,fp(d,2)),-2);acc(g,mul(c,d),4);fq_nmod_poly_set_coeff(Pol,1,g.x,Kbase);
  g=fp(d,2);acc(g,d,-2);fq_nmod_poly_set_coeff(Pol,2,g.x,Kbase);
  g=F(7);fq_nmod_poly_set_coeff(Pol,3,g.x,Kbase);g=F(3);fq_nmod_poly_set_coeff(Pol,4,g.x,Kbase);
  auto qp=[&](int i){
   F g;if(i==0)g=q0;if(i==1)g=q1;if(i==2){acc(g,fp(c,3),-5);acc(g,fp(c,2),-4);acc(g,mul(c,fp(d,2)),-4);acc(g,mul(c,d),8);}if(i==3){acc(g,fp(d,2),8);acc(g,d,3);}if(i==4)g=F(-2);if(i==5)g=F(-3);return g;
  };
  for(int i=0;i<=5;i++){g=qp(i);fq_nmod_poly_set_coeff(BB,i+1,g.x,Kbase);}
  fq_nmod_poly_gcd(G,Pol,BB,Kbase);
  fq_nmod_poly_factor_t L;fq_nmod_poly_factor_init(L,Kbase);F l;fq_nmod_poly_factor(L,l.x,G,Kbase);
  for(int i=0;i<L->num;i++){
   int h=fq_nmod_poly_degree(L->poly+i,Kbase);if(h!=1){cout<<"b extension "<<db<<" "<<h<<endl;continue;}
   F b,v;fq_nmod_poly_get_coeff(v.x,L->poly+i,0,Kbase);acc(b,v,-1);
   F refl;acc(refl,o,2);acc(refl,d,-1);
   vector<F> us={d};if(refl.zero()||Q(refl).zero())us.push_back(refl);
   for(auto &u:us){
    cout<<"CASE "<<db<<" "<<q0.zero();for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
    for(auto &y:{b,c,d,u,q0})for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(y.x,j);
    cout<<endl;
   }
  }
  fq_nmod_poly_factor_clear(L,Kbase);
 }
 for(auto *s:{Pol,BB,G})fq_nmod_poly_clear(s,Kbase);
 }
 }
 fq_nmod_ctx_clear(Kbase);
}
int main(){ifstream f("m5-798-inner-proj-hg.in");array<int,3> h;while(f>>h[0]>>h[1]>>h[2])H.push_back(h);int db;while(cin>>db){nmod_poly_t mod;nmod_poly_init(mod,19);for(int j=0;j<=db;j++){int a;cin>>a;nmod_poly_set_coeff_ui(mod,j,a);}atlas(db,mod);nmod_poly_clear(mod);}}
