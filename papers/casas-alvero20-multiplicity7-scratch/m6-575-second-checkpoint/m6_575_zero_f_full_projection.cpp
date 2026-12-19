#include <flint/nmod_mpoly.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <fstream>
#include <iostream>
#include <cassert>
using namespace std;
int main(){
 nmod_mpoly_ctx_t C;nmod_mpoly_ctx_init(C,3,ORD_LEX,19);
 nmod_mpoly_t D,U,V,W,G,R,B,T;for(auto f:{D,U,V,W,G,R,B,T})nmod_mpoly_init(f,C);
 ifstream in("m6-575-zero-f-full-shape.log");string s;getline(in,s);
 for(auto f:{D,U,V}){int n;in>>s>>n;assert(s=="terms");for(int i=0;i<n;i++){ulong e[3],p;in>>e[0]>>e[1]>>e[2]>>p;nmod_mpoly_set_coeff_ui_ui(f,p,e,C);}}
 if(!nmod_mpoly_resultant(W,U,V,0,C))return 2;
 if(!nmod_mpoly_gcd(G,W,D,C))return 3;
 cout<<"shared "<<nmod_mpoly_degree_si(G,1,C)<<" "<<nmod_mpoly_degree_si(G,2,C)<<endl;
 nmod_mpoly_divides(R,W,G,C);nmod_mpoly_divides(T,D,G,C);
 if(!nmod_mpoly_resultant(V,R,T,2,C))return 4;
 nmod_poly_t p;nmod_poly_init(p,19);if(!nmod_mpoly_get_nmod_poly(p,V,1,C))return 5;
 cout<<"PROJECTION "<<nmod_poly_degree(p)<<endl;
 nmod_poly_factor_t L;nmod_poly_factor_init(L);nmod_poly_factor(L,p);
 for(int i=0;i<L->num;i++){auto f=L->p+i;int n=nmod_poly_degree(f);cout<<"FACTOR "<<n;for(int j=0;j<=n;j++)cout<<" "<<nmod_poly_get_coeff_ui(f,j);cout<<endl;}
 for(auto f:{R,T,G}){
  cout<<"TERMS "<<nmod_mpoly_length(f,C)<<endl;
  for(int i=0;i<nmod_mpoly_length(f,C);i++){ulong e[3];nmod_mpoly_get_term_exp_ui(e,f,i,C);cout<<e[1]<<" "<<e[2]<<" "<<nmod_mpoly_get_term_coeff_ui(f,i,C)<<endl;}
 }
}
