#include <flint/nmod_mpoly.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
nmod_mpoly_ctx_t K;
const char* v[]={"t","e","c"};
using P=nmod_mpoly_struct*;
P mk(){P z=new nmod_mpoly_struct;nmod_mpoly_init(z,K);return z;}
void de(P z){nmod_mpoly_clear(z,K);delete z;}
void info(const string &s,P p){
 cerr<<s<<" "<<nmod_mpoly_length(p,K)<<" deg ";
 for(int j=0;j<3;j++)cerr<<nmod_mpoly_degree_si(p,j,K)<<" ";
 cerr<<endl;
}
int main(){
 nmod_mpoly_ctx_init(K,3,ORD_DEGREVLEX,19);
 string l;vector<P> p;
 while(getline(cin,l)){P z=mk();if(nmod_mpoly_set_str_pretty(z,l.c_str(),v,K))return 2;p.push_back(z);}
 P G=mk(),R=mk(),D=mk();
 if(!nmod_mpoly_gcd(G,p[0],p[1],K))return 3;info("gcd",G);
 nmod_mpoly_divides(p[0],p[0],G,K);nmod_mpoly_divides(p[1],p[1],G,K);
 if(!nmod_mpoly_resultant(R,p[0],p[1],2,K))return 4;
 if(!nmod_mpoly_is_zero(R,K)){
  while(nmod_mpoly_gcd(G,R,p[2],K)&&nmod_mpoly_total_degree_si(G,K)>0){nmod_mpoly_divides(D,R,G,K);nmod_mpoly_swap(R,D,K);}
 }
 info("proj",R);nmod_mpoly_print_pretty(R,v,K);cout<<endl;
}
