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
int main(int argc,char**argv){
 nmod_mpoly_ctx_init(K,3,ORD_DEGREVLEX,19);
 vector<P> Q;string s;
 while(getline(cin,s)){P q=mk();if(nmod_mpoly_set_str_pretty(q,s.c_str(),v,K))return 2;Q.push_back(q);}
 if(Q.size()!=16)return 3;
 P T=mk(),E=mk(),C=mk(),one=mk(),U=mk(),N=mk(),R=mk(),S=mk(),D=mk();
 nmod_mpoly_gen(T,0,K);nmod_mpoly_gen(E,1,K);nmod_mpoly_gen(C,2,K);nmod_mpoly_one(one,K);
 vector<P> known={one,E,Q[15],C};nmod_mpoly_set(U,Q[0],K);
 for(P x:known){
  nmod_mpoly_sub(N,T,x,K);
  if(!nmod_mpoly_divides(U,U,N,K)){cerr<<"could not remove known root"<<endl;return 4;}
 }
 info("residual Q",U);
 auto strip=[&](P q){
  if(nmod_mpoly_is_zero(q,K))return;
  for(int j=7;j<16;j++){
   P p=Q[j];
   if(nmod_mpoly_total_degree_si(p,K)<=0)continue;
   while(nmod_mpoly_divides(N,q,p,K))nmod_mpoly_swap(q,N,K);
  }
 };
 auto get=[&](P q,int deriv,int k){
  if(k==0)nmod_mpoly_set(q,Q[deriv==2?5:6],K);
  else if(k==5){if(!nmod_mpoly_resultant(q,U,Q[deriv],0,K))return false;}
  else {P set[]={known[k-1],E,C};if(!nmod_mpoly_compose_nmod_mpoly(q,Q[deriv],set,K,K))return false;}
  strip(q);return true;
 };
 int i0=argc>1?stoi(argv[1]):0,j0=argc>2?stoi(argv[2]):0;
 int i1=argc>1?i0+1:5,j1=argc>2?j0+1:5;
 for(int i=i0;i<i1;i++){
  if(!get(R,2,i))return 5;info("B "+to_string(i),R);
  for(int j=j0;j<j1;j++){
   if(!get(S,3,j))return 6;info("D "+to_string(j),S);
   if(!nmod_mpoly_gcd(D,R,S,K))return 7;
   if(nmod_mpoly_total_degree_si(D,K)>0){info("common "+to_string(i)+","+to_string(j),D);continue;}
   if(!nmod_mpoly_resultant(D,R,S,2,K))return 8;
   cout<<i<<" "<<j<<" ";nmod_mpoly_print_pretty(D,v,K);cout<<endl;info("projection "+to_string(i)+","+to_string(j),D);
  }
 }
}
