#include <flint/nmod_mpoly.h>
#include <algorithm>
#include <functional>
#include <numeric>
#include <queue>
#include <string>
#include <vector>
#include <iostream>
using namespace std;
using P=nmod_mpoly_struct*;
using M=vector<ulong>;
nmod_mpoly_ctx_t ctx;
P np(){auto p=new nmod_mpoly_struct;nmod_mpoly_init(p,ctx);return p;}
void del(P p){nmod_mpoly_clear(p,ctx);delete p;}
M lm(P p,int n){M a(n);nmod_mpoly_get_term_exp_ui(a.data(),p,0,ctx);return a;}
bool mon_divides(const M&a,const M&b){for(size_t i=0;i<a.size();i++)if(a[i]>b[i])return false;return true;}
M lcm(const M&a,const M&b){M x=a;for(size_t i=0;i<a.size();i++)x[i]=max(a[i],b[i]);return x;}
int deg(const M&a){return accumulate(a.begin(),a.end(),0);}
struct Pair {int i,j,d;M c;};
struct Cmp {bool operator()(const Pair&a,const Pair&b)const{return a.d>b.d;}};
int main(int argc,char**argv){
 int n=argc-1;const char**vars=(const char**)(argv+1);
 nmod_mpoly_ctx_init(ctx,n,ORD_DEGREVLEX,19);
 vector<P> G,Q,sorted;vector<M>L;vector<int>S;
 vector<vector<bool>>done;priority_queue<Pair,vector<Pair>,Cmp> pairs;
 P u=np(),v=np(),s=np(),r=np(),x=np(),q=np();size_t steps=0; P target=np();if(nmod_mpoly_set_str_pretty(target,"7*e-6*d-1",vars,ctx))return 5;
 auto add=[&](P z){int j=G.size();G.push_back(z);Q.push_back(np());L.push_back(lm(z,n));S.push_back(nmod_mpoly_total_degree_si(z,ctx));done.push_back(vector<bool>(j,false));
  sorted.push_back(z); sort(sorted.begin(),sorted.end(),[&](P x,P y){return x->length<y->length;});
  for(int i=0;i<j;i++){auto c=lcm(L[i],L[j]); if(deg(c)==deg(L[i])+deg(L[j])) done[j][i]=true;
    else pairs.push({i,j,max(S[i]-deg(L[i]),S[j]-deg(L[j]))+deg(c),c});}
 };
 string line;
 while(getline(cin,line)){if(line.empty())continue;P p=np();
 if(nmod_mpoly_set_str_pretty(p,line.c_str(),vars,ctx))return 3;
 if(!nmod_mpoly_is_zero(p,ctx)){nmod_mpoly_make_monic(p,p,ctx);add(p);}else del(p);}
 while(!pairs.empty()){auto a=pairs.top();pairs.pop();bool chain=false;
 for(int k=0;k<(int)L.size();k++)if(k!=a.i&&k!=a.j&&done[max(k,a.i)][min(k,a.i)]&&done[max(k,a.j)][min(k,a.j)]&&mon_divides(L[k],a.c)){chain=true;break;}
 done[a.j][a.i]=true;if(chain)continue;
 auto e=a.c,f=a.c;
 for(int i=0;i<n;i++){e[i]-=L[a.i][i];f[i]-=L[a.j][i];}
 nmod_mpoly_zero(x,ctx);nmod_mpoly_zero(q,ctx);
 nmod_mpoly_set_coeff_ui_ui(x,1,e.data(),ctx);nmod_mpoly_set_coeff_ui_ui(q,1,f.data(),ctx);
 nmod_mpoly_mul(u,x,G[a.i],ctx);nmod_mpoly_mul(v,q,G[a.j],ctx);nmod_mpoly_sub(s,u,v,ctx);
 nmod_mpoly_divrem_ideal(Q.data(),r,s,sorted.data(),sorted.size(),ctx);
 if(++steps%100==0)cerr<<"step "<<steps<<" basis "<<G.size()<<" pending "<<pairs.size()<<" degree "<<a.d<<"\n";
 if (steps%500==0){FILE* fp=fopen("fast-gb-snapshot.txt","w");if(fp){
 for(size_t i=0;i<G.size();i++){
 bool kill=false;for(size_t k=0;k<G.size();k++)if(i!=k&&mon_divides(L[k],L[i])&&(L[k]!=L[i]||k<i)){kill=true;break;}if(kill)continue;
 nmod_mpoly_fprint_pretty(fp,G[i],vars,ctx);fputc(10,fp);}
 fclose(fp);}}
 if(nmod_mpoly_is_zero(r,ctx))continue;
 auto printq=[&](int j){auto it=find(G.begin(),G.end(),sorted[j]);cout<<distance(G.begin(),it)<<" ";nmod_mpoly_print_pretty(Q[j],vars,ctx);puts("");};
 vector<int> ids;
 for(size_t j=0;j<Q.size();j++)if(!nmod_mpoly_is_zero(Q[j],ctx))ids.push_back(j);
 cout<<a.i<<" "<<a.j<<" "<<nmod_mpoly_get_term_coeff_ui(r,0,ctx)<<" "<<ids.size()<<"\n";
 for(int j:ids)printq(j);

 if(nmod_mpoly_total_degree_si(r,ctx)==0){cout<<"UNIT\n";return 0;}
 P z=np();nmod_mpoly_make_monic(z,r,ctx);add(z);S.back()=max(S.back(),a.d);
 if(S.back()<=1||nmod_mpoly_total_degree_si(z,ctx)<=1){
 nmod_mpoly_divrem_ideal(Q.data(),r,target,sorted.data(),sorted.size(),ctx);
 if(nmod_mpoly_is_zero(r,ctx)){ids.clear();
 for(size_t j=0;j<Q.size();j++)if(!nmod_mpoly_is_zero(Q[j],ctx))ids.push_back(j);
 cout<<"TARGET "<<ids.size()<<"\n";for(int j:ids)printq(j);return 0;
 }}

 }
 cerr<<"done "<<steps<<" pairs "<<G.size()<<" polynomials\n";
 for(size_t i=0;i<G.size();i++){bool kill=false;for(size_t k=0;k<G.size();k++)if(i!=k&&mon_divides(L[k],L[i])&&(L[k]!=L[i]||k<i)){kill=true;break;}if(kill)continue;
 }
}
