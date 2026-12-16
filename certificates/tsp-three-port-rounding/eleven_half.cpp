#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int n=11, m=15;
constexpr int all=(1<<n)-1, hu=(1<<11)-1, uu=((1<<m)-1)^hu;
using Ed=array<pair<int,int>,m>;
using Masks=array<int,3>;
bool supports_only=false;
size_t support_count=0;
vector<array<int,n>> aut;
set<U> seen;
map<vector<int>,array<int,3>> hist;
int idx[n][n];
pair<int,int> edge(int a,int b){return {min(a,b),max(a,b)};}
bool fixed(int a,int b){return a>=3 && (a-3)%2==0 && b==a+1;}
struct DS {
 array<int,n> p; int c=n;
 DS(){iota(p.begin(),p.end(),0);}
 int root(int a) const {while(a!=p[a])a=p[a];return a;}
 bool join(int a,int b){a=root(a);b=root(b);if(a==b)return false;p[b]=a;--c;return true;}
};
bool aug(const Ed& E,array<DS,3> D,int rem,Masks& take){
 int need=D[0].c+D[1].c+D[2].c-3;
 if(!need)return true;
 if(need>popcount((unsigned)rem))return false;
 int best=-1, bmask=0, bcount=4;
 for(int s=rem;s;s&=s-1){
  int j=countr_zero((unsigned)s);auto [a,b]=E[j];
  int w=0;for(int z=0;z<3;++z)if(D[z].root(a)!=D[z].root(b))w|=1<<z;
  int k=popcount((unsigned)w);
  if(k && k<bcount){best=j;bmask=w;bcount=k;}
 }
 if(best<0)return false;
 int bit=1<<best;
 auto [a,b]=E[best];
 for(int s=bmask;s;s&=s-1){
  int z=countr_zero((unsigned)s);
  auto T=D;T[z].join(a,b);take[z]|=bit;
  if(aug(E,T,rem^bit,take))return true;
  take[z]^=bit;
 }
 return aug(E,D,rem^bit,take);
}
bool certify(const Ed& E,Masks& O,Masks& A){
 array<vector<int>,3> lists;
 // Solve parity with each component of a fixed spanning forest, enumerating only nonforest bits.
 DS base;int chords=0;
 array<vector<pair<int,int>>,n> tree;
 for(int j=0;j<m;++j){auto [a,b]=E[j];if(base.join(a,b)){tree[a].emplace_back(b,j);tree[b].emplace_back(a,j);}else chords|=1<<j;}
 if(base.c!=1)throw logic_error("certificate graph disconnected");
 vector<array<int,3>> path;
 const auto walk=[&](auto&& self,int a,int par)->void{for(auto [b,j]:tree[a])if(b!=par){self(self,b,a);path.push_back({b,a,j});}};
 walk(walk,0,-1);
 for(int q=chords;;q=(q-1)&chords){
  int v=0;
  for(int s=q;s;s&=s-1){int j=countr_zero((unsigned)s);auto [a,b]=E[j];v^=(1<<a)|(1<<b);}
  for(int z=0;z<3;++z){
   int t=v^7^(1<<z),r=q;
   for(auto [a,b,j]:path)if(t>>a&1){r|=1<<j;t^=(1<<a)|(1<<b);}
   if(t)throw logic_error("parity");
   lists[z].push_back(r);
  }
  if(!q)break;
 }
 for(int p:lists[0])for(int q:lists[1]){
  if(((p|q)&uu)!=uu)continue;
  for(int r:lists[2]){
   if((p&q&r&hu)||(((p&q)|(q&r)|(r&p))&uu)!=uu)continue;
   O={p,q,r};A={};
   array<DS,3> D;
   for(int j=0;j<m;++j){
    auto [a,b]=E[j];for(int z=0;z<3;++z)if((O[z]|uu)>>j&1)D[z].join(a,b);
   }
   if(aug(E,D,hu&~(p|q|r),A))return true;
  }
 }
 return false;
}
void inspect(const vector<int>& sizes,const vector<pair<int,int>>& half){
 U K=0;for(auto [a,b]:half){if(fixed(a,b))return;K|=U(1)<<idx[a][b];}
 if(seen.count(K))return;
 for(auto& p:aut){
  U t=0;for(auto [a,b]:half)t|=U(1)<<idx[p[a]][p[b]];
  seen.insert(t);
 }
 if(supports_only){
  for(auto [a,b]:half)cout<<a<<","<<b<<" ";
  cout<<endl;
  ++support_count;
  return;
 }
 Ed E;copy(half.begin(),half.end(),E.begin());
 for(int a=3,j=11;a<n;a+=2,++j)E[j]={a,a+1};
 auto& H=hist[sizes];
 for(int s=1;s<(1<<(n-1));++s){
  int cap=0;
  for(int j=0;j<m;++j){auto [a,b]=E[j];if((s>>a^s>>b)&1)cap+=j<11?1:2;}
  if(cap<(0<(s&7)&&(s&7)<7?2:4)){++H[0];return;}
 }
 Masks O,A;
 bool ok=certify(E,O,A);
 if(ok){
  for(int z=0;z<3;++z){
   DS d;int parity=0;
   for(int j=0;j<m;++j){
    auto [a,b]=E[j];
    if(O[z]>>j&1)parity^=(1<<a)|(1<<b);
    if((O[z]|A[z]|uu)>>j&1)d.join(a,b);
   }
   if(d.c!=1||parity!=(7^(1<<z)))throw logic_error("bad witness");
  }
  for(int j=0;j<m;++j){
   int degree=0;
   for(int z=0;z<3;++z)degree+=(O[z]>>j&1)?1:(((A[z]|uu)>>j&1)?2:0);
   if(degree>(j<11?2:4))throw logic_error("bad budget");
  }
 }
 ++H[ok?1:2];
 cout<<(ok?"PASS":"FAIL");
 for(auto [a,b]:E)cout<<" "<<a<<","<<b;
 if(ok)for(int z=0;z<3;++z)cout<<" "<<O[z]<<","<<A[z];
 cout<<endl;
}
int main(int argc,char**argv){
 supports_only=argc==2 && string(argv[1])=="--supports-only";
 int j=0;for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)idx[a][b]=idx[b][a]=j++;
 array<int,3> ports={0,1,2};array<int,4> pairs={3,5,7,9};
 do{do{
  for(int r=0;r<16;++r){
   array<int,n> p;copy(ports.begin(),ports.end(),p.begin());
   for(int j=0;j<4;++j){p[2*j+3]=pairs[j]+(r>>j&1);p[2*j+4]=pairs[j]+1-(r>>j&1);}
   aut.push_back(p);
  }
 }while(next_permutation(pairs.begin(),pairs.end()));}
 while(next_permutation(ports.begin(),ports.end()));
 vector<vector<int>> patterns={{11},{3,8},{4,7},{5,6},{3,3,5},{3,4,4}};
 array<int,n> p;iota(p.begin(),p.end(),0);
 do{
  for(auto& K:patterns){
   vector<pair<int,int>> E;bool valid=true;int a=0,old=-1,oldk=-1;
   for(int k:K){
    if(*min_element(p.begin()+a,p.begin()+a+k)!=p[a]||p[a+1]>p[a+k-1]||(oldk==k&&p[a]<old)){valid=false;break;}
    for(int j=0;j<k;++j)E.push_back(edge(p[a+j],p[a+(j+1)%k]));
    old=p[a];oldk=k;a+=k;
   }
   if(valid)inspect(K,E);
  }
 }while(next_permutation(p.begin(),p.end()));
 const map<vector<int>,array<int,3>> expected={
  {{11},{62,308,0}},{{3,8},{25,86,0}},{{4,7},{28,81,0}},
  {{5,6},{19,70,0}},{{3,3,5},{6,17,0}},{{3,4,4},{12,23,0}}
 };
 if(supports_only){
  if(support_count!=737)throw logic_error("support count");
  return 0;
 }
 if(hist!=expected)throw logic_error("orbit accounting or failed certificate");
 for(auto [K,H]:hist){for(int k:K)cerr<<k<<" ";cerr<<" reject "<<H[0]<<" pass "<<H[1]<<" failed "<<H[2]<<endl;}
}
