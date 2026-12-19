#include <flint/nmod_mpoly.h>
#include <iostream>
#include <flint/nmod_mpoly_factor.h>
#include <fstream>
#include <cassert>
using namespace std;
int main(){
 nmod_mpoly_ctx_t C;nmod_mpoly_ctx_init(C,4,ORD_LEX,19);
 nmod_mpoly_t H,D,E,U,V,W,G,R,B,T,J,I;for(auto f:{H,D,E,U,V,W,G,R,B,T,J,I})nmod_mpoly_init(f,C);
 ifstream in("m6-575-repeat-a-distinct-dense.log");string s;
 for(auto f:{D,E,U,V,B,T,H}){int n;in>>s>>n;assert(s=="terms");for(int i=0;i<n;i++){ulong e[4],p;in>>e[0]>>e[1]>>e[2]>>e[3]>>p;nmod_mpoly_set_coeff_ui_ui(f,p,e,C);}}
 auto sh=[&](auto f){cout<<nmod_mpoly_length(f,C)<<" terms "<<nmod_mpoly_degree_si(f,1,C)<<" "<<nmod_mpoly_degree_si(f,2,C)<<" "<<nmod_mpoly_degree_si(f,3,C)<<endl;};
 auto strip=[&](nmod_mpoly_t f){while(true){assert(nmod_mpoly_gcd(J,H,f,C));if(nmod_mpoly_is_one(J,C)||nmod_mpoly_is_zero(f,C))break;assert(nmod_mpoly_divides(I,f,J,C));nmod_mpoly_set(f,I,C);}};
 assert(nmod_mpoly_resultant(W,U,V,0,C));strip(W);sh(W);
 assert(nmod_mpoly_resultant(G,B,T,0,C));strip(G);sh(G);
 strip(D);strip(E);assert(nmod_mpoly_resultant(R,D,E,3,C));strip(R);sh(R);
 assert(nmod_mpoly_resultant(T,D,W,3,C));strip(T);sh(T);
 assert(nmod_mpoly_gcd(I,R,T,C));sh(I);nmod_mpoly_set(E,I,C);
 assert(nmod_mpoly_resultant(T,D,G,3,C));strip(T);sh(T);
 assert(nmod_mpoly_gcd(I,E,T,C));sh(I);nmod_mpoly_print_pretty(I,nullptr,C);cout<<endl;
 nmod_mpoly_factor_t L;nmod_mpoly_factor_init(L,C);assert(nmod_mpoly_factor(L,I,C));for(int j=0;j<L->num;j++){nmod_mpoly_print_pretty(L->poly+j,nullptr,C);cout<<" ^ "<<fmpz_get_ui(L->exp+j)<<endl;}
}
