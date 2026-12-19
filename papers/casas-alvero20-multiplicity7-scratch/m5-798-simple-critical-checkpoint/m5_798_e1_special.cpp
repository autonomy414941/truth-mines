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
F pref(const F&x,const F&d,const F&c){
 F y;acc(y,fp(x,5),-3);acc(y,fp(x,4),-2);
 F u;acc(u,fp(d,2),8);acc(u,d,3);add(y,mul(u,fp(x,3)));
 u=F();acc(u,fp(c,3),-5);acc(u,fp(c,2),-4);acc(u,mul(c,fp(d,2)),-4);acc(u,mul(c,d),8);add(y,mul(u,fp(x,2)));
 return y;
}

void special(int dg,const nmod_poly_t mod,int dd) {
 fq_nmod_ctx_init_modulus(Kbase,mod,"v");
 {
 F b,o(1),z,d(dd),u(2-dd);fq_nmod_gen(b.x,Kbase);
 if(dg==1)b=F(-long(nmod_poly_get_coeff_ui(mod,0)));
 auto delta=[&](const F&x){return mul(sub(fp(x,12),o),inv(sub(x,o)));};
 auto emit=[&](const F&b,const F&c,const F&K,const F&q0){
  cout<<"CASE "<<dg<<" "<<q0.zero();for(int j=0;j<=dg;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
  for(auto &v:{b,c,d,u,K})for(int j=0;j<dg;j++)cout<<" "<<nmod_poly_get_coeff_ui(v.x,j);cout<<endl;
 };
 if(!(dg==2&&nmod_poly_get_coeff_ui(mod,0)==16&&nmod_poly_get_coeff_ui(mod,1)==0)){
  F c(1),q1,p1=pref(o,d,c),p2=pref(F(2),d,c);
  acc(q1,fp(b,4),3);acc(q1,fp(b,3),7);
  F q=fp(d,2);acc(q,d,-2);add(q1,mul(q,fp(b,2)));
  q=F(-9);acc(q,fp(d,2),-4);acc(q,d,8);acc(q1,mul(q,b),10);
  F K=mul(sub(sub(p1,p2),q1),inv(delta(F(2))));
  F q0=sub(sub(sub(z,K),q1),p1);if(!K.zero())emit(b,c,K,q0);
 }else{
  for(auto eta:{F(0)}){(void)eta;}
  F eta;fq_nmod_gen(eta.x,Kbase);assert(fp(eta,2)==F(3));
  for(auto sgn:{1,-1}){
   F c=o;acc(c,eta,sgn*(dd-1));assert(!c.zero()&&!(c==o));
   F p1=pref(o,d,c),p2=pref(F(2),d,c),pc=pref(c,d,c);
   F f2=sub(p2,p1),fc=mul(sub(pc,p1),inv(sub(c,o)));
   F A=sub(delta(F(2)),delta(c));if(A.zero()){if(fc==f2)cout<<"special A zero"<<endl;continue;}
   F K=mul(sub(fc,f2),inv(A));if(K.zero())continue;
   F q1=sub(sub(z,mul(K,delta(F(2)))),f2);
   F q0=sub(sub(sub(z,K),p1),q1);
   fq_nmod_poly_t Pol,Q,G;for(auto *s:{Pol,Q,G})fq_nmod_poly_init(s,Kbase);
   F a=sub(z,q1);fq_nmod_poly_set_coeff(Pol,0,a.x,Kbase);
   a=F();acc(a,fp(c,3),7);acc(a,fp(c,2),-2);acc(a,mul(c,fp(d,2)),-2);acc(a,mul(c,d),4);fq_nmod_poly_set_coeff(Pol,1,a.x,Kbase);
   a=fp(d,2);acc(a,d,-2);fq_nmod_poly_set_coeff(Pol,2,a.x,Kbase);
   a=F(7);fq_nmod_poly_set_coeff(Pol,3,a.x,Kbase);a=F(3);fq_nmod_poly_set_coeff(Pol,4,a.x,Kbase);
   for(int i=0;i<=12;i++)if(i==0||i==1||i==2||i==3||i==4||i==5||i==12){
    a=F();if(i==0)a=q0;if(i==1)a=q1;if(i==2){acc(a,fp(c,3),-5);acc(a,fp(c,2),-4);acc(a,mul(c,fp(d,2)),-4);acc(a,mul(c,d),8);}if(i==3){acc(a,fp(d,2),8);acc(a,d,3);}if(i==4)a=F(-2);if(i==5)a=F(-3);if(i==12)a=K;
    fq_nmod_poly_set_coeff(Q,i+1,a.x,Kbase);
   }
   fq_nmod_poly_gcd(G,Pol,Q,Kbase);fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F w;fq_nmod_poly_factor(W,w.x,G,Kbase);
   for(int i=0;i<W->num;i++)if(fq_nmod_poly_degree(W->poly+i,Kbase)==1){
    F bb,v;fq_nmod_poly_get_coeff(v.x,W->poly+i,0,Kbase);acc(bb,v,-1);emit(bb,c,K,q0);
   }else cout<<"special b extension"<<endl;
   fq_nmod_poly_factor_clear(W,Kbase);for(auto *s:{Pol,Q,G})fq_nmod_poly_clear(s,Kbase);
  }
 }
 }
 fq_nmod_ctx_clear(Kbase);
}
int main(){int d,k;while(cin>>d>>k){nmod_poly_t mod;nmod_poly_init(mod,19);for(int i=0;i<=k;i++){int s;cin>>s;nmod_poly_set_coeff_ui(mod,i,s);}special(k,mod,d);nmod_poly_clear(mod);}}
