#include <flint/nmod_mpoly.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <iostream>
#include <fstream>
#include <cassert>
using namespace std;
int main(int argc,char **argv){
 nmod_mpoly_ctx_t C;nmod_mpoly_ctx_init(C,3,ORD_LEX,19);
 nmod_mpoly_t D,U,V,W,G,R,B,T,H,J,I;for(auto f:{D,U,V,W,G,R,B,T,H,J,I})nmod_mpoly_init(f,C);
 ifstream in(argv[1]);string s;
 for(auto f:{D,U,V,B,T,H}){int n;in>>s>>n;assert(s=="terms");for(int i=0;i<n;i++){ulong e[3],p;in>>e[0]>>e[1]>>e[2]>>p;nmod_mpoly_set_coeff_ui_ui(f,p,e,C);}}
 assert(nmod_mpoly_resultant(W,U,V,0,C));assert(nmod_mpoly_resultant(G,B,T,0,C));
 auto strip=[&](nmod_mpoly_t f){
    while(true){assert(nmod_mpoly_gcd(J,H,f,C));if(nmod_mpoly_is_one(J,C)||nmod_mpoly_is_zero(f,C))break;
    assert(nmod_mpoly_divides(I,f,J,C));nmod_mpoly_set(f,I,C);}
 };
 for(auto f:{D,W,G})strip(f);
 assert(nmod_mpoly_resultant(R,D,W,2,C));assert(nmod_mpoly_resultant(T,D,G,2,C));
 assert(nmod_mpoly_gcd(J,R,T,C));// leave final determinant factors explicit
 cout<<"DEGREES "<<nmod_mpoly_degree_si(R,1,C)<<" "<<nmod_mpoly_degree_si(T,1,C)<<" "<<nmod_mpoly_degree_si(J,1,C)<<endl;
 nmod_poly_t p;nmod_poly_init(p,19);assert(nmod_mpoly_get_nmod_poly(p,J,1,C));
 if(!nmod_poly_is_zero(p)){
 nmod_poly_factor_t L;nmod_poly_factor_init(L);nmod_poly_factor(L,p);
 for(int i=0;i<L->num;i++){auto f=L->p+i;int n=nmod_poly_degree(f);cout<<"FACTOR "<<n;for(int j=0;j<=n;j++)cout<<" "<<nmod_poly_get_coeff_ui(f,j);cout<<endl;}
 }
 for(auto f:{D,W,G,H}){
  cout<<"TERMS "<<nmod_mpoly_length(f,C)<<endl;
  for(int i=0;i<nmod_mpoly_length(f,C);i++){ulong e[3];nmod_mpoly_get_term_exp_ui(e,f,i,C);cout<<e[1]<<" "<<e[2]<<" "<<nmod_mpoly_get_term_coeff_ui(f,i,C)<<endl;}
 }
}
