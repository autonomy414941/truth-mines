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
F pref2(const F&x,const F&d,const F&c,const F&e,bool incl,const F&b){
 F y;acc(y,fp(x,5),-3);acc(y,mul(fp(x,4),e),-2);
 F u;acc(u,fp(d,2),8);acc(u,mul(d,e),3);add(y,mul(u,fp(x,3)));
 u=F();acc(u,fp(c,3),-5);acc(u,mul(e,fp(c,2)),-4);acc(u,mul(c,fp(d,2)),-4);acc(u,mul(mul(c,d),e),8);add(y,mul(u,fp(x,2)));
 if(incl){F q;acc(q,fp(b,4),3);acc(q,mul(e,fp(b,3)),7);F s=fp(d,2);acc(s,mul(e,d),-2);add(q,mul(s,fp(b,2)));acc(q,mul(u,b),10);add(y,mul(q,x));}
 return y;
}
void atlas(int db,const nmod_poly_t mod,int E,int D,int n) {
 fq_nmod_ctx_init_modulus(Kbase,mod,"v");
 {
 F e(E),d(D),b,z,o(1);fq_nmod_gen(b.x,Kbase);if(db==1)b=F(-long(nmod_poly_get_coeff_ui(mod,0)));
 fq_nmod_poly_t G,T;fq_nmod_poly_init(G,Kbase);fq_nmod_poly_init(T,Kbase);
 for(int l=0;l<n;l++){
  fq_nmod_poly_zero(T,Kbase);
  int k;cin>>k;vector<F> v(100);
  for(int j=0;j<k;j++){int i,m,w;cin>>i>>m>>w;acc(v[i],fp(b,m),w);}
  for(int i=0;i<100;i++)fq_nmod_poly_set_coeff(T,i,v[i].x,Kbase);
  fq_nmod_poly_gcd(G,G,T,Kbase);
 }
 fq_nmod_poly_factor_t L;fq_nmod_poly_factor_init(L,Kbase);F v;fq_nmod_poly_factor(L,v.x,G,Kbase);
 for(int i=0;i<L->num;i++){
  int h=fq_nmod_poly_degree(L->poly+i,Kbase);if(h!=1){cout<<"c extension "<<E<<" "<<D<<" "<<db<<" "<<h<<endl;continue;}
  F c,s;fq_nmod_poly_get_coeff(s.x,L->poly+i,0,Kbase);acc(c,s,-1);
  F q0=sub(z,pref2(o,d,c,e,true,b));
  auto Q=[&](const F&x){return sub(pref2(x,d,c,e,true,b),pref2(o,d,c,e,true,b));};
  assert(b.zero()||Q(b).zero());assert(c.zero()||Q(c).zero());assert(d.zero()||Q(d).zero());assert(e.zero()||Q(e).zero());
  vector<F> us={d};F u;acc(u,e,2);acc(u,d,-1);if(!(u==d)&&(u.zero()||Q(u).zero()))us.push_back(u);
  for(auto& u:us){
   cout<<"CASE "<<db<<" "<<q0.zero();for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
   for(auto &y:{b,c,d,e,u,q0})for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(y.x,j);
   cout<<endl;
  }
 }
 fq_nmod_poly_factor_clear(L,Kbase);fq_nmod_poly_clear(G,Kbase);fq_nmod_poly_clear(T,Kbase);
 }
 fq_nmod_ctx_clear(Kbase);
}
int main(){int E,D,k,n;while(cin>>E>>D>>k>>n){nmod_poly_t mod;nmod_poly_init(mod,19);for(int i=0;i<=k;i++){int w;cin>>w;nmod_poly_set_coeff_ui(mod,i,w);}atlas(k,mod,E,D,n);nmod_poly_clear(mod);}}
