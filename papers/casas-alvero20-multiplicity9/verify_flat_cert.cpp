#include <flint/nmod_mpoly.h>
#include <cstddef>
#include <cstdio>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using P=nmod_mpoly_struct*;
nmod_mpoly_ctx_t ctx;
P make(){P p=new nmod_mpoly_struct;nmod_mpoly_init(p,ctx);return p;}
int main(int argc,char**argv){
 int n=argc-2;auto names=(const char**)(argv+2);
 nmod_mpoly_ctx_init(ctx,n,ORD_DEGREVLEX,19);
 vector<P> G;string l;ifstream in(argv[1]);
 if(!in)return 2;
 while(getline(in,l)){P g=make();if(nmod_mpoly_set_str_pretty(g,l.c_str(),names,ctx)||nmod_mpoly_is_zero(g,ctx))return 3;
 nmod_mpoly_make_monic(g,g,ctx);G.push_back(g);}
 P u=make(),v=make(),q=make(),m=make();
 size_t k=0;
 while(getline(cin,l)){
  if(l=="UNIT"){
   if(G.back()->length!=1||nmod_mpoly_total_degree_si(G.back(),ctx)!=0)return 4;
   if(getline(cin,l))return 5;
   cout<<"VERIFIED polynomial-identity certificate; "<<k<<" steps\n";
   return 0;
  }

  if(l.rfind("TARGET ",0)==0){
   if(nmod_mpoly_set_str_pretty(u,"7*e-6*d-1",names,ctx))return 14;
   int nq=stoi(l.substr(7));if(nq<1)return 15;
   for(int j=0;j<nq;j++){
    if(!getline(cin,l))return 16;auto z=l.find(' ');if(z==string::npos)return 17;
    long t=stol(l.substr(0,z));if(t<0||t>=int(G.size()))return 18;
    if(nmod_mpoly_set_str_pretty(q,l.c_str()+z+1,names,ctx))return 19;
    nmod_mpoly_mul(v,q,G[t],ctx);nmod_mpoly_sub(u,u,v,ctx);
   }
   if(!nmod_mpoly_is_zero(u,ctx)||getline(cin,l))return 20;
   cout<<"VERIFIED targeted polynomial-identity certificate; "<<k<<" steps\n";return 0;
  }
  istringstream head(l);long i,j,c,nq;head>>i>>j>>c>>nq;
  if(!head||i<0||j<0||i>=int(G.size())||j>=int(G.size())||nq<0||c<=0||c>=19)return 6;
  vector<ulong> e(n),f(n);nmod_mpoly_get_term_exp_ui(e.data(),G[i],0,ctx);nmod_mpoly_get_term_exp_ui(f.data(),G[j],0,ctx);
  for(int a=0;a<n;a++){ulong u0=e[a],v0=f[a];e[a]=max(u0,v0)-u0;f[a]=max(u0,v0)-v0;}
  nmod_mpoly_zero(m,ctx);nmod_mpoly_set_coeff_ui_ui(m,1,e.data(),ctx);nmod_mpoly_mul(u,m,G[i],ctx);
  nmod_mpoly_zero(m,ctx);nmod_mpoly_set_coeff_ui_ui(m,1,f.data(),ctx);nmod_mpoly_mul(v,m,G[j],ctx);
  P r=make();nmod_mpoly_sub(r,u,v,ctx);
  for(long s=0;s<nq;s++){
   if(!getline(cin,l))return 7;
   auto z=l.find(' ');if(z==string::npos)return 8;
   long t=stol(l.substr(0,z));if(t<0||t>=int(G.size()))return 9;
   if(nmod_mpoly_set_str_pretty(q,l.c_str()+z+1,names,ctx))return 10;
   nmod_mpoly_mul(v,q,G[t],ctx);nmod_mpoly_sub(r,r,v,ctx);
  }
  if(nmod_mpoly_is_zero(r,ctx)||nmod_mpoly_get_term_coeff_ui(r,0,ctx)!=ulong(c))return 11;
  nmod_mpoly_make_monic(r,r,ctx);G.push_back(r);k++;
 }
 return 12;
}
