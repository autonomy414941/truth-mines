#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <iostream>
using namespace std;
int main(){
 int d=12;nmod_poly_t F;nmod_poly_init(F,19);bool yes=false;
 for(int x=1;x<30000&&!yes;x++){
  nmod_poly_zero(F);nmod_poly_set_coeff_ui(F,d,1);int v=x;
  for(int j=0;j<d&&v;j++){nmod_poly_set_coeff_ui(F,j,v%19);v/=19;}
  yes=nmod_poly_is_irreducible(F);
 }
 if(!yes)return 2;
 fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,F,"u");fq_nmod_t v;fq_nmod_init(v,C);
 fq_nmod_poly_t P;fq_nmod_poly_init(P,C);fq_nmod_set_ui(v,17,C);fq_nmod_poly_set_coeff(P,0,v,C);
 fq_nmod_set_ui(v,1,C);fq_nmod_poly_set_coeff(P,2,v,C);fq_nmod_set_ui(v,10,C);fq_nmod_poly_set_coeff(P,1,v,C);fq_nmod_set_ui(v,1,C);fq_nmod_set_ui(v,10,C);fq_nmod_poly_set_coeff(P,12,v,C);
 fq_nmod_poly_factor_t T;fq_nmod_poly_factor_init(T,C);fq_nmod_poly_factor(T,v,P,C);
 if(T->num!=12)return 3;
 cout<<d;for(int j=0;j<=d;j++)cout<<" "<<nmod_poly_get_coeff_ui(F,j);cout<<endl;
 for(int i=0;i<T->num;i++){
  if(fq_nmod_poly_degree(T->poly+i,C)!=1||T->exp[i]!=1)return 4;
  fq_nmod_poly_get_coeff(v,T->poly+i,0,C);fq_nmod_neg(v,v,C);
  for(int j=0;j<d;j++)cout<<nmod_poly_get_coeff_ui(v,j)<<(j+1==d?'\n':' ');
 }
 fq_nmod_poly_factor_clear(T,C);fq_nmod_poly_clear(P,C);fq_nmod_clear(v,C);fq_nmod_ctx_clear(C);nmod_poly_clear(F);
}
