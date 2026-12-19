#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <numeric>
#include <iostream>
using namespace std;
int main(){
 int row,k;while(cin>>row){
  nmod_poly_t Q,F;nmod_poly_init(Q,19);nmod_poly_init(F,19);
  for(int j=0;j<=6;j++){cin>>k;nmod_poly_set_coeff_ui(Q,j,k);}
  nmod_poly_factor_t ff;nmod_poly_factor_init(ff);nmod_poly_factor(ff,Q);int d=1;
  for(int i=0;i<ff->num;i++)d=lcm(d,(int)nmod_poly_degree(ff->p+i));
  if(d==1)nmod_poly_set_coeff_ui(F,1,1);
  else{
   bool yes=false;
   for(int a=0;a<19&&!yes;a++)for(int b=1;b<19&&!yes;b++)for(int c=0;c<19&&!yes;c++){
    nmod_poly_zero(F);nmod_poly_set_coeff_ui(F,d,1);nmod_poly_set_coeff_ui(F,0,b);nmod_poly_set_coeff_ui(F,1,a);
    if(d>2)nmod_poly_set_coeff_ui(F,2,c);yes=nmod_poly_is_irreducible(F);
   }
   if(!yes)return 2;
  }
  fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,F,"h");
  fq_nmod_poly_t P;fq_nmod_poly_init(P,C);fq_nmod_t z;fq_nmod_init(z,C);
  for(int j=0;j<=6;j++){fq_nmod_set_ui(z,nmod_poly_get_coeff_ui(Q,j),C);fq_nmod_poly_set_coeff(P,j,z,C);}
  fq_nmod_poly_factor_t f;fq_nmod_poly_factor_init(f,C);fq_nmod_poly_factor(f,z,P,C);
  cout<<row<<" "<<d<<" "<<f->num;
  for(int j=0;j<=d;j++)cout<<" "<<nmod_poly_get_coeff_ui(F,j);
  for(int i=0;i<f->num;i++){
   auto p=f->poly+i;if(fq_nmod_poly_degree(p,C)!=1)return 3;
   fq_nmod_poly_get_coeff(z,p,0,C);fq_nmod_neg(z,z,C);
   cout<<" "<<f->exp[i];for(int j=0;j<d;j++)cout<<" "<<nmod_poly_get_coeff_ui(z,j);
  }cout<<endl;
  fq_nmod_poly_factor_clear(f,C);fq_nmod_clear(z,C);fq_nmod_poly_clear(P,C);fq_nmod_ctx_clear(C);
  nmod_poly_factor_clear(ff);nmod_poly_clear(Q);nmod_poly_clear(F);
 }
}
