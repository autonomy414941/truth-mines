#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <numeric>
#include <iostream>
using namespace std;
long K0[7][2]={{4,2},{0,0},{16,3},{13,14},{4,0},{0,0},{1,0}};
void lin(fq_nmod_t x,long a,long b,const fq_nmod_t u,const fq_nmod_ctx_t C){
 fq_nmod_t v;fq_nmod_init(v,C);fq_nmod_set_si(v,b,C);fq_nmod_mul(x,v,u,C);fq_nmod_set_si(v,a,C);fq_nmod_add(x,x,v,C);fq_nmod_clear(v,C);
}
void Qq(fq_nmod_poly_t P,fq_nmod_t v,const fq_nmod_t u,const fq_nmod_ctx_t C){fq_nmod_poly_zero(P,C);for(int j=0;j<7;j++){lin(v,K0[j][0],K0[j][1],u,C);fq_nmod_poly_set_coeff(P,j,v,C);}}
int main(){
 nmod_poly_t F;nmod_poly_init(F,19);nmod_poly_set_coeff_ui(F,0,13);nmod_poly_set_coeff_ui(F,1,9);nmod_poly_set_coeff_ui(F,2,1);
 fq_nmod_ctx_t C0;fq_nmod_ctx_init_modulus(C0,F,"q");fq_nmod_t u0,v0;fq_nmod_init(u0,C0);fq_nmod_init(v0,C0);fq_nmod_gen(u0,C0);
 fq_nmod_poly_t P0;fq_nmod_poly_init(P0,C0);Qq(P0,v0,u0,C0);
 fq_nmod_poly_factor_t f0;fq_nmod_poly_factor_init(f0,C0);fq_nmod_poly_factor(f0,v0,P0,C0);int d=1;
 for(int j=0;j<f0->num;j++)d=lcm(d,(int)fq_nmod_poly_degree(f0->poly+j,C0));d*=2;
 fq_nmod_poly_factor_clear(f0,C0);fq_nmod_poly_clear(P0,C0);fq_nmod_clear(u0,C0);fq_nmod_clear(v0,C0);fq_nmod_ctx_clear(C0);
 bool yes=false;
 for(int a=0;a<19&&!yes;a++)for(int b=1;b<19&&!yes;b++)for(int c=0;c<19&&!yes;c++){
  nmod_poly_zero(F);nmod_poly_set_coeff_ui(F,d,1);nmod_poly_set_coeff_ui(F,0,b);nmod_poly_set_coeff_ui(F,1,a);
  if(d>2)nmod_poly_set_coeff_ui(F,2,c);yes=nmod_poly_is_irreducible(F);
 }
 if(!yes)return 2;
 fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,F,"h");fq_nmod_t u,v;fq_nmod_init(u,C);fq_nmod_init(v,C);
 fq_nmod_poly_t P;fq_nmod_poly_init(P,C);
 for(int j=0;j<3;j++){fq_nmod_set_ui(v,j==0?13:j==1?9:1,C);fq_nmod_poly_set_coeff(P,j,v,C);}
 fq_nmod_poly_factor_t fac;fq_nmod_poly_factor_init(fac,C);fq_nmod_poly_factor(fac,v,P,C);if(fac->num!=2)return 3;
 fq_nmod_poly_get_coeff(u,fac->poly,0,C);fq_nmod_neg(u,u,C);fq_nmod_poly_factor_clear(fac,C);
 Qq(P,v,u,C);fq_nmod_poly_factor_init(fac,C);fq_nmod_poly_factor(fac,v,P,C);
 cout<<d<<" "<<fac->num;
 for(int j=0;j<=d;j++)cout<<" "<<nmod_poly_get_coeff_ui(F,j);
 for(int j=0;j<d;j++)cout<<" "<<nmod_poly_get_coeff_ui(u,j);
 for(int i=0;i<fac->num;i++){
  auto p=fac->poly+i;if(fq_nmod_poly_degree(p,C)!=1)return 4;
  fq_nmod_poly_get_coeff(v,p,0,C);fq_nmod_neg(v,v,C);
  cout<<" "<<fac->exp[i];for(int j=0;j<d;j++)cout<<" "<<nmod_poly_get_coeff_ui(v,j);
 }
 cout<<endl;
 fq_nmod_poly_factor_clear(fac,C);fq_nmod_clear(u,C);fq_nmod_clear(v,C);fq_nmod_poly_clear(P,C);fq_nmod_ctx_clear(C);nmod_poly_clear(F);
}

