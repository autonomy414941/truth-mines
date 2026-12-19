#include <flint/nmod_mpoly.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;
int main(int argc,char**argv){
 nmod_mpoly_ctx_t C;nmod_mpoly_ctx_init(C,1,ORD_LEX,19);const char* v[]={"e"};
 nmod_mpoly_t M;nmod_mpoly_init(M,C);
 nmod_poly_t A,B,U;nmod_poly_init(A,19);nmod_poly_init(B,19);nmod_poly_init(U,19);
 for(int i=1;i<argc;i++){
  ifstream f(argv[i]);string p;
  int j=0;while(getline(f,p)){
   if(p.empty())continue;
   if(j++) {cerr<<"unexpected extra component: "<<argv[i]<<endl;return 2;}
   if(nmod_mpoly_set_str_pretty(M,p.c_str(),v,C))return 3;
   nmod_poly_zero(U);for(int z=0;z<nmod_mpoly_length(M,C);z++){
    ulong h;nmod_mpoly_get_term_exp_ui(&h,M,z,C);nmod_poly_set_coeff_ui(U,h,nmod_mpoly_get_term_coeff_ui(M,z,C));
   }
  }
  if(j==0){cerr<<"incomplete projection"<<endl;return 4;}
  cerr<<argv[i]<<" deg "<<nmod_poly_degree(U)<<endl;
  if(i==1)nmod_poly_set(A,U);else nmod_poly_gcd(A,A,U);
 }
 cerr<<"gcd degree "<<nmod_poly_degree(A)<<endl;
 nmod_poly_factor_t f;nmod_poly_factor_init(f);nmod_poly_factor(f,A);
 for(int i=0;i<f->num;i++){
   auto p=f->p+i;cout<<nmod_poly_degree(p)<<" "<<f->exp[i];
   for(int j=0;j<=nmod_poly_degree(p);j++)cout<<" "<<nmod_poly_get_coeff_ui(p,j);
   cout<<endl;
 }
}
