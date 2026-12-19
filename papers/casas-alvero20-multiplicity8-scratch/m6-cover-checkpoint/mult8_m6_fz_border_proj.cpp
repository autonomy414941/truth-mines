#include <flint/nmod_mpoly.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <iostream>
#include <string>
using namespace std;
int main(){nmod_mpoly_ctx_t K;nmod_mpoly_ctx_init(K,3,ORD_DEGREVLEX,19);const char *v[]={"t","e","c"};
 nmod_mpoly_t R[3],P,U;for(int i=0;i<3;i++)nmod_mpoly_init(R[i],K);
 nmod_mpoly_init(P,K);nmod_mpoly_init(U,K);for(int i=0;i<3;i++){string s;if(!getline(cin,s))return 2;if(nmod_mpoly_set_str_pretty(R[i],s.c_str(),v,K))return 3;}
 nmod_poly_t A,B;nmod_poly_init(A,19);nmod_poly_init(B,19);
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
  if(!nmod_mpoly_resultant(P,R[i],R[j],2,K))return 4;
  nmod_poly_zero(B);for(int k=0;k<nmod_mpoly_length(P,K);k++){ulong u[3];nmod_mpoly_get_term_exp_ui(u,P,k,K);if(u[0]||u[2])return 5;nmod_poly_set_coeff_ui(B,u[1],nmod_mpoly_get_term_coeff_ui(P,k,K));}
  nmod_poly_gcd(A,A,B);
 }
 nmod_poly_factor_t F;nmod_poly_factor_init(F);nmod_poly_factor(F,A);
 for(int k=0;k<F->num;k++){auto p=F->p+k;int d=nmod_poly_degree(p);cout<<d<<" "<<F->exp[k];for(int i=0;i<=d;i++)cout<<" "<<nmod_poly_get_coeff_ui(p,i);cout<<endl;}
 nmod_poly_factor_clear(F);nmod_poly_clear(A);nmod_poly_clear(B);
 for(int i=0;i<3;i++)nmod_mpoly_clear(R[i],K);nmod_mpoly_clear(P,K);nmod_mpoly_clear(U,K);nmod_mpoly_ctx_clear(K);
}

