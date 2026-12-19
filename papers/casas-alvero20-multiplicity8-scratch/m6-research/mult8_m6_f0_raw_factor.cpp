#include <flint/fq_nmod_poly_factor.h>
#include <flint/nmod_poly.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <iostream>
#include <string>
using namespace std;
#include "mult8_m6_f0_analyze.hpp"
int main(){
 string label;int deg,m,o,p,e,f0,M;
 while(cin>>label>>deg>>m>>o>>p>>e>>f0>>M) {
  nmod_poly_t f;nmod_poly_init(f,19);
  for(int i=0,k;i<=deg;i++){cin>>k;nmod_poly_set_coeff_ui(f,i,k);}
  fq_nmod_ctx_t K;fq_nmod_ctx_init_modulus(K,f,"w");
  fq_nmod_t zero,one,u,v,b,c,d,z,w,l,h,t;for(auto e:{zero,one,u,v,b,c,d,z,w,l,h,t})fq_nmod_init(e,K);
  fq_nmod_one(one,K);fq_nmod_gen(u,K);
  fq_nmod_poly_t F,G,Q,H,Z,A0,B0,E0,F0;for(auto e:{F,G,Q,H,Z,A0,B0,E0,F0})fq_nmod_poly_init(e,K);
  auto load=[&](fq_nmod_poly_t P,int L){
    for(int i=0;i<=L;i++){
     fq_nmod_zero(z,K);
     for(int j=0,k;j<deg;j++){cin>>k;nmod_poly_set_coeff_ui(z,j,k);}
     fq_nmod_poly_set_coeff(P,i,z,K);
    }
  };
  load(F,m);load(A0,o);load(B0,p);load(E0,e);load(F0,f0);
  fq_nmod_poly_t bi,powA,tmp,K0;for(auto a:{bi,powA,tmp,K0})fq_nmod_poly_init(a,K);
  fq_nmod_poly_one(powA,K);fq_nmod_poly_neg(bi,B0,K);
  int NN;cin>>NN;load(G,NN);
  int fd=fq_nmod_poly_degree(F,K);
  if(fd>0)fq_nmod_poly_rem(G,G,F,K);
  for(int j=M-1;j>=0;j--){
   cin>>NN;fq_nmod_poly_zero(K0,K);load(K0,NN);
   if(fd>0){
    fq_nmod_poly_mulmod(powA,powA,A0,F,K);fq_nmod_poly_mulmod(G,G,bi,F,K);fq_nmod_poly_mulmod(tmp,K0,powA,F,K);
   }else{
    fq_nmod_poly_mul(powA,powA,A0,K);fq_nmod_poly_mul(G,G,bi,K);fq_nmod_poly_mul(tmp,K0,powA,K);
   }
   fq_nmod_poly_add(G,G,tmp,K);
  }
  for(auto e:{bi,powA,tmp,K0})fq_nmod_poly_clear(e,K);
  bool go=true;
  if(m>=0){
   fq_nmod_poly_gcd(H,F,G,K);int dx=fq_nmod_poly_degree(H,K);
   if(dx!=1){cout<<label<<" gcd "<<dx<<" deg "<<deg<<endl;go=false;if(dx>1){fq_nmod_poly_factor_t ff;fq_nmod_poly_factor_init(ff,K);fq_nmod_poly_factor(ff,z,H,K);for(int i=0;i<ff->num;i++){cout<<"factor "<<fq_nmod_poly_degree(ff->poly+i,K)<<" ";fq_nmod_poly_print_pretty(ff->poly+i,"v",K);cout<<endl;}fq_nmod_poly_factor_clear(ff,K);}}
   else {fq_nmod_poly_get_coeff(v,H,0,K);fq_nmod_neg(v,v,K);}
  }
  if(go){
   fq_nmod_set_ui(t,G_RATIO,K);
   if(m>=0&&(fq_nmod_equal(u,v,K)||fq_nmod_equal(u,t,K)||fq_nmod_equal(v,t,K)||fq_nmod_is_zero(u,K)||fq_nmod_is_zero(v,K)||fq_nmod_is_one(u,K)||fq_nmod_is_one(v,K))){
    cout<<label<<" colliding"<<endl;go=false;
   }
   fq_nmod_set(b,u,K);fq_nmod_set(c,v,K);
   if(go){
    fq_nmod_poly_evaluate_fq_nmod(z,A0,c,K);fq_nmod_poly_evaluate_fq_nmod(w,B0,c,K);
    bool other=fq_nmod_is_zero(z,K)&&fq_nmod_is_zero(w,K);
    if(other){fq_nmod_poly_evaluate_fq_nmod(z,E0,c,K);fq_nmod_poly_evaluate_fq_nmod(w,F0,c,K);}
    if(fq_nmod_is_zero(z,K)){
     cout<<label<<" denominator-zero "<<fq_nmod_is_zero(w,K)<<endl;go=false;
     if(fq_nmod_is_zero(w,K)){for(auto p:{b,c}){for(int i=0;i<deg;i++)cout<<nmod_poly_get_coeff_ui(p,i)<<",";cout<<" ";}cout<<endl;}
    }else {
     fq_nmod_inv(z,z,K);fq_nmod_mul(d,w,z,K);fq_nmod_neg(d,d,K);

    }
   }
  }
  if(go)analyze(label,deg,b,c,d,K);
  for(auto e:{F,G,Q,H,Z,A0,B0,E0,F0})fq_nmod_poly_clear(e,K);
  for(auto e:{zero,one,u,v,b,c,d,z,w,l,h,t})fq_nmod_clear(e,K);fq_nmod_ctx_clear(K);nmod_poly_clear(f);
 }
}
