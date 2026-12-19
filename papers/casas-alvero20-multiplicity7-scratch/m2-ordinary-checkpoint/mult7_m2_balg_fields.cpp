#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <numeric>
#include <iostream>
#include <vector>
using namespace std;
void mkq(fq_nmod_poly_t P,fq_nmod_t b,const fq_nmod_ctx_t C){
 fq_nmod_t x,y;fq_nmod_init(x,C);fq_nmod_init(y,C);
 fq_nmod_mul_ui(x,b,13,C);fq_nmod_set_ui(y,16,C);fq_nmod_add(x,x,y,C);fq_nmod_poly_set_coeff(P,12,x,C);
 fq_nmod_mul_ui(x,b,10,C);fq_nmod_poly_set_coeff(P,1,x,C);
 fq_nmod_mul_ui(x,b,15,C);fq_nmod_set_ui(y,2,C);fq_nmod_add(x,x,y,C);fq_nmod_poly_set_coeff(P,0,x,C);
 fq_nmod_set_ui(x,1,C);fq_nmod_poly_set_coeff(P,2,x,C);
 fq_nmod_clear(x,C);fq_nmod_clear(y,C);
}
int main(int argc,char**argv){
 vector<vector<int>> F={{7,1},{9,9,8,5,-3,1},{-1,-6,-4,8,-1,7,1}};
 auto f=F[atoi(argv[1])];int d=f.size()-1;nmod_poly_t M,K;nmod_poly_init(M,19);nmod_poly_init(K,19);
 for(int i=0;i<=d;i++)nmod_poly_set_coeff_ui(M,i,(f[i]+19)%19);
 fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,M,"b");fq_nmod_t b,x;fq_nmod_init(b,C);fq_nmod_init(x,C);fq_nmod_gen(b,C);
 fq_nmod_poly_t P;fq_nmod_poly_init(P,C);mkq(P,b,C);
 fq_nmod_poly_factor_t R;fq_nmod_poly_factor_init(R,C);fq_nmod_poly_factor(R,x,P,C);long l=1;
 for(int i=0;i<R->num;i++)l=lcm(l,fq_nmod_poly_degree(R->poly+i,C));
 fq_nmod_poly_factor_clear(R,C);fq_nmod_poly_clear(P,C);fq_nmod_clear(b,C);fq_nmod_clear(x,C);fq_nmod_ctx_clear(C);
 int D=l*d;bool ok=false;for(int i=1;i<30000&&!ok;i++){int j=i;nmod_poly_zero(K);nmod_poly_set_coeff_ui(K,D,1);for(int h=0;h<D&&j;h++){nmod_poly_set_coeff_ui(K,h,j%19);j/=19;}ok=nmod_poly_is_irreducible(K);}
 if(!ok)return 2;fq_nmod_ctx_init_modulus(C,K,"u");fq_nmod_init(b,C);fq_nmod_init(x,C);fq_nmod_poly_init(P,C);
 for(int i=0;i<=d;i++){fq_nmod_set_ui(x,(f[i]+19)%19,C);fq_nmod_poly_set_coeff(P,i,x,C);}
 fq_nmod_poly_factor_init(R,C);fq_nmod_poly_factor(R,x,P,C);if(fq_nmod_poly_degree(R->poly,C)!=1)return 3;
 fq_nmod_poly_get_coeff(b,R->poly,0,C);fq_nmod_neg(b,b,C);fq_nmod_poly_factor_clear(R,C);
 fq_nmod_poly_zero(P,C);mkq(P,b,C);fq_nmod_poly_factor_init(R,C);fq_nmod_poly_factor(R,x,P,C);
 cout<<D<<" "<<R->num;for(int i=0;i<=D;i++)cout<<" "<<nmod_poly_get_coeff_ui(K,i);for(int i=0;i<D;i++)cout<<" "<<nmod_poly_get_coeff_ui(b,i);cout<<endl;
 for(int i=0;i<R->num;i++){
  if(fq_nmod_poly_degree(R->poly+i,C)!=1)return 4;
  fq_nmod_poly_get_coeff(x,R->poly+i,0,C);fq_nmod_neg(x,x,C);
  cout<<R->exp[i];for(int j=0;j<D;j++)cout<<" "<<nmod_poly_get_coeff_ui(x,j);cout<<endl;
 }
 fq_nmod_poly_factor_clear(R,C);fq_nmod_poly_clear(P,C);fq_nmod_clear(b,C);fq_nmod_clear(x,C);fq_nmod_ctx_clear(C);nmod_poly_clear(M);nmod_poly_clear(K);
}
