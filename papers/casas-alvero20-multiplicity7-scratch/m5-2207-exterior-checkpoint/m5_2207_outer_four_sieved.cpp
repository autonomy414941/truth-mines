#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mpoly.h>
#include <fstream>
#include <iostream>
#include <string>
#include <cassert>
using namespace std;
int main(){
 nmod_mpoly_ctx_t C;nmod_mpoly_ctx_init(C,2,ORD_LEX,19);
 nmod_mpoly_t A,B,D,H,G,T;
 for(auto v:{A,B,D,H,G,T})nmod_mpoly_init(v,C);
 auto read=[&](istream& f,nmod_mpoly_t p){string s;int n;f>>s>>n;assert(s=="terms");for(int i=0;i<n;i++){ulong e[2],c;f>>e[0]>>e[1]>>c;nmod_mpoly_set_coeff_ui_ui(p,c,e,C);}};
 ifstream r("m5-2207-outer-four-resultants.log"),s("m5-2207-outer-four-H1.log");
 string l;for(int i=0;i<3;i++){getline(r,l);getline(s,l);}
 read(r,A);read(r,B);read(r,D);read(s,H);
 nmod_poly_t p,q,g;nmod_poly_init(p,19);nmod_poly_init(q,19);nmod_poly_init(g,19);
 if(!nmod_mpoly_resultant(G,A,B,1,C))return 2;
 if(!nmod_mpoly_get_nmod_poly(p,G,0,C))return 3;
 cout<<"raw projection "<<nmod_poly_degree(p)<<endl;
 if(!nmod_mpoly_resultant(T,B,H,1,C))return 4;
 if(!nmod_mpoly_get_nmod_poly(q,T,0,C))return 5;
 nmod_poly_gcd(g,p,q);cout<<"sieved projection "<<nmod_poly_degree(g)<<endl;
 nmod_poly_factor_t L;nmod_poly_factor_init(L);nmod_poly_factor(L,g);
 for(int i=0;i<L->num;i++){auto f=L->p+i;int n=nmod_poly_degree(f);cout<<"FACTOR "<<n;for(int j=0;j<=n;j++)cout<<" "<<nmod_poly_get_coeff_ui(f,j);cout<<endl;}
}
