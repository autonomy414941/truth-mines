#include <flint/nmod_poly.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_mpoly.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <iostream>
#include <vector>
using namespace std;using P=fq_nmod_mpoly_struct*;
struct Term{ulong t,z,c;vector<int>A;};
int main(){int n;cin>>n;for(int id=0;id<n;id++){int d;cin>>d;
 nmod_poly_t f;nmod_poly_init(f,19);cout<<"e "<<id;
 for(int i=0,v;i<=d;i++){cin>>v;nmod_poly_set_coeff_ui(f,i,v);cout<<" "<<v;}cout<<endl;
 fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,f,"u");
 fq_nmod_mpoly_ctx_t K;fq_nmod_mpoly_ctx_init(K,2,ORD_DEGREVLEX,C);
 fq_nmod_t x,c,w,h,g,u;for(auto p:{x,c,w,h,g,u})fq_nmod_init(p,C);
 auto el=[&](fq_nmod_t x,const vector<int>& a){fq_nmod_zero(x,C);for(int i=0;i<d;i++)nmod_poly_set_coeff_ui(x,i,a[i]);};
 vector<vector<Term>> T(14);
 for(auto &V:T){int m;cin>>m;while(m--){Term t;cin>>t.t>>t.z>>t.c;t.A.resize(d);for(int &j:t.A)cin>>j;V.push_back(t);}}
 fq_nmod_poly_t A,B,G,R,S;for(auto p:{A,B,G,R,S})fq_nmod_poly_init(p,C);
 for(int i=0;i<2;i++)for(auto &r:T[i]){if(r.t||r.z)return 2;el(x,r.A);fq_nmod_poly_set_coeff(i==0?A:B,r.c,x,C);}
 fq_nmod_poly_gcd(G,A,B,C);cout<<"c gcd "<<fq_nmod_poly_degree(G,C)<<endl;
 fq_nmod_poly_factor_t F;fq_nmod_poly_factor_init(F,C);
 if(fq_nmod_poly_degree(G,C)>0)fq_nmod_poly_factor(F,u,G,C);
 for(int j=0;j<F->num;j++){
  auto p=F->poly+j;long cp=fq_nmod_poly_degree(p,C);if(cp!=1){cout<<"relative c unresolved degree "<<cp<<endl;continue;}
  fq_nmod_poly_get_coeff(x,p,0,C);fq_nmod_poly_get_coeff(w,p,1,C);fq_nmod_inv(w,w,C);fq_nmod_mul(c,x,w,C);fq_nmod_neg(c,c,C);cout<<"c ";fq_nmod_print_pretty(c,C);cout<<endl;
  auto mk=[&](){auto p=new fq_nmod_mpoly_struct;fq_nmod_mpoly_init(p,K);return p;};auto del=[&](P p){fq_nmod_mpoly_clear(p,K);delete p;};
  vector<P> V;
  for(int i=2;i<14;i++){
   P p=mk();for(auto &r:T[i]){el(x,r.A);fq_nmod_pow_ui(w,c,r.c,C);fq_nmod_mul(x,x,w,C);
    ulong v[2]={r.t,r.z};fq_nmod_mpoly_get_coeff_fq_nmod_ui(w,p,v,K);fq_nmod_add(x,x,w,C);fq_nmod_mpoly_set_coeff_fq_nmod_ui(p,x,v,K);}
   V.push_back(p);
  }
  bool o=false;for(int i=7;i<12;i++)if(fq_nmod_mpoly_is_zero(V[i],K))o=true;
  if(o){cout<<"special anchor"<<endl;for(auto p:V)del(p);continue;}
  P H=mk(),Z=mk();
  for(int i=1;i<=3;i++){
   if(!fq_nmod_mpoly_resultant(H,V[0],V[i],0,K))return 4;
   if(i>1)fq_nmod_mpoly_mul(H,H,V[i+2],K);
   if(!fq_nmod_mpoly_is_zero(H,K)&&fq_nmod_mpoly_total_degree_si(V[6],K)>0)
    while(fq_nmod_mpoly_divides(Z,H,V[6],K))fq_nmod_mpoly_swap(H,Z,K);
   fq_nmod_poly_zero(S,C);
   for(int i=0;i<fq_nmod_mpoly_length(H,K);i++){
    ulong v[2];fq_nmod_mpoly_get_term_exp_ui(v,H,i,K);if(v[0])return 5;
    fq_nmod_mpoly_get_term_coeff_fq_nmod(x,H,i,K);fq_nmod_poly_set_coeff(S,v[1],x,C);
   }
   if(i==1)fq_nmod_poly_set(R,S,C);else fq_nmod_poly_gcd(R,R,S,C);
  }
  cout<<"z gcd "<<fq_nmod_poly_degree(R,C)<<" ";fq_nmod_poly_print_pretty(R,"z",C);cout<<endl;
  del(H);del(Z);for(auto p:V)del(p);
 }
 fq_nmod_poly_factor_clear(F,C);for(auto p:{A,B,G,R,S})fq_nmod_poly_clear(p,C);
 for(auto p:{x,c,w,h,g,u})fq_nmod_clear(p,C);
 fq_nmod_mpoly_ctx_clear(K);fq_nmod_ctx_clear(C);nmod_poly_clear(f);
 }}

