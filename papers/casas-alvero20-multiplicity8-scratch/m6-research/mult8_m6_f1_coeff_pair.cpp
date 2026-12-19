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
 vector<P>P0;string s;
 while(getline(cin,s)){P q=mk();if(nmod_mpoly_set_str_pretty(q,s.c_str(),v,K))return 2;P0.push_back(q);}
 if(P0.size()!=16)return 3;
 P R=mk(),S=mk(),A=mk(),B=mk(),G=mk(),H=mk();
 auto strip=[&](P q){
  if(nmod_mpoly_is_zero(q,K))return;
  for(int j=7;j<16;j++){
   P p=P0[j];
   if(nmod_mpoly_total_degree_si(p,K)<=0)continue;
   int k=0;while(nmod_mpoly_divides(B,q,p,K)){nmod_mpoly_swap(q,B,K);k++;}
   if(k)cerr<<"stripe "<<j<<" "<<k<<endl;
  }
 };
 for(int i:{1,2,3}){
 if(!nmod_mpoly_resultant(R,P0[0],P0[i],0,K)){cerr<<"failed "<<i<<endl;return 4;}
 if(i!=1)nmod_mpoly_mul(R,R,P0[i+3],K);
 strip(R);info("Rstrip",R);
 nmod_mpoly_print_pretty(R,v,K);cout<<endl;
 }
 for(auto p:P0)de(p);for(auto p:{R,S,A,B,G,H})de(p);
 nmod_mpoly_ctx_clear(K);
}
