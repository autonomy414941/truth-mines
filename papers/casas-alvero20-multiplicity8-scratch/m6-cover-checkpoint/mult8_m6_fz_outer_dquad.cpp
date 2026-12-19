#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <numeric>
#include <iostream>
#include <vector>
using namespace std;
int main(){
 nmod_poly_t P;nmod_poly_init(P,19);
 int X[11]={1,13,15,4,0,1,0,0,0,0,4};
 for(int j=0;j<11;j++)nmod_poly_set_coeff_ui(P,j,X[j]);
 nmod_poly_factor_t FF;nmod_poly_factor_init(FF);nmod_poly_factor(FF,P);
 for(int j=-1;j<FF->num;j++){
  int a=j<0?1:nmod_poly_degree(FF->p+j);int d=lcm(a,2);
  nmod_poly_t f;nmod_poly_init(f,19);bool yes=false;
  for(int x=0;x<19&&!yes;x++)for(int b=1;b<19&&!yes;b++)for(int c=0;c<19&&!yes;c++){
   nmod_poly_zero(f);nmod_poly_set_coeff_ui(f,d,1);nmod_poly_set_coeff_ui(f,0,b);nmod_poly_set_coeff_ui(f,1,x);if(d>2)nmod_poly_set_coeff_ui(f,2,c);yes=nmod_poly_is_irreducible(f);
  }
  if(!yes)return 2;
  fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,f,"h");
  fq_nmod_poly_t S;fq_nmod_poly_init(S,C);
  fq_nmod_t u,v,w;for(auto p:{u,v,w})fq_nmod_init(p,C);
  auto set=[&](int k,int a){fq_nmod_set_si(u,a,C);fq_nmod_poly_set_coeff(S,k,u,C);};
  set(0,-6);set(1,4);set(2,1);
  fq_nmod_poly_factor_t G;fq_nmod_poly_factor_init(G,C);fq_nmod_poly_factor(G,w,S,C);
  fq_nmod_poly_get_coeff(v,G->poly,0,C);fq_nmod_neg(v,v,C);fq_nmod_poly_factor_clear(G,C);
  fq_nmod_poly_zero(S,C);
  if(j<0)set(1,1);else for(int k=0;k<=a;k++)set(k,nmod_poly_get_coeff_ui(FF->p+j,k));
  fq_nmod_poly_factor_init(G,C);fq_nmod_poly_factor(G,w,S,C);
  for(int i=0;i<gcd(a,2);i++){
   fq_nmod_poly_get_coeff(u,G->poly+i,0,C);fq_nmod_neg(u,u,C);
   // If both quadratic factors coincide with d polynomial, use both roots in order.
   cout<<d;for(int k=0;k<=d;k++)cout<<" "<<nmod_poly_get_coeff_ui(f,k);
   for(auto p:{v,u})for(int k=0;k<d;k++)cout<<" "<<nmod_poly_get_coeff_ui(p,k);
   cout<<endl;
  }
  fq_nmod_poly_factor_clear(G,C);for(auto p:{u,v,w})fq_nmod_clear(p,C);
  fq_nmod_poly_clear(S,C);fq_nmod_ctx_clear(C);nmod_poly_clear(f);
 }
 nmod_poly_factor_clear(FF);nmod_poly_clear(P);
}

