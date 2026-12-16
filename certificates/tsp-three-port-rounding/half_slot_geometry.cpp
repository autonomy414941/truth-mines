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
#ifndef SLOT_COUNT
#define SLOT_COUNT 13
#endif
constexpr int n=SLOT_COUNT, m=n+(n-3)/2, pairs=(n-3)/2;
constexpr int hu=(1<<n)-1, uu=((1<<m)-1)^hu;
using Ed=array<pair<int,int>,m>;
using Masks=array<int,3>;
using Pattern=array<int,n>;
pair<int,int> edge(int a,int b){return {min(a,b),max(a,b)};}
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
vector<vector<int>> partitions(int left,int lo=3){
 if(!left)return {{}};
 vector<vector<int>> out;
 for(int k=lo;k<=left;++k)for(auto a:partitions(left-k,k)){
  a.insert(a.begin(),k);out.push_back(a);
 }
 return out;
}
U key(const Pattern& p){U v=0;for(int j=0;j<n;++j)v|=U(p[j])<<(4*j);return v;}
int main(){
 map<vector<int>,array<int,3>> total;
 for(auto K:partitions(n)){
  vector<Pattern> aut;
  vector<int> off={0};for(int k:K)off.push_back(off.back()+k);
  vector<int> order(K.size());iota(order.begin(),order.end(),0);
  Pattern pi{};
  do{
   bool ok=true;
   for(unsigned j=0;j<K.size();++j)if(K[j]!=K[order[j]])ok=false;
   if(!ok)continue;
   const auto rotations=[&](auto&& self,unsigned a)->void{
    if(a==K.size()){aut.push_back(pi);return;}
    int k=K[a];
    for(int sh=0;sh<k;++sh)for(int rev:{-1,1}){
     for(int j=0;j<k;++j)pi[off[a]+j]=off[order[a]]+(sh+rev*j+k)%k;
     self(self,a+1);
    }
   };
   rotations(rotations,0);
  }while(next_permutation(order.begin(),order.end()));
  set<U> seen;
  Ed E;
  array<int,n> near{};
  for(unsigned a=0;a<K.size();++a)for(int j=0;j<K[a];++j){
   auto [u,v]=edge(off[a]+j,off[a]+(j+1)%K[a]);
   E[off[a]+j]={u,v};near[u]|=1<<v;near[v]|=1<<u;
  }
  array<int,3> stats{};
  Pattern p{};
  const auto visit=[&](){
   U k=key(p);
   if(seen.count(k))return;
   Pattern transformed{};
   for(auto& a:aut){
    for(int i=0;i<n;++i)transformed[a[i]]=p[i]==15?15:a[p[i]];
    seen.insert(key(transformed));
   }
   array<int,pairs> blocks{};int j=0;
   for(int i=0;i<n;++i)if(i<p[i]&&p[i]!=15)blocks[j++]=(1<<i)|(1<<p[i]);
   if(j!=pairs)throw logic_error("pair count");
   for(int s=1;s<1<<pairs;++s){
    int A=0,cap=0;
    for(int j=0;j<pairs;++j)if(s>>j&1)A|=blocks[j];
    for(int j=0;j<n;++j){auto [a,b]=E[j];cap+=(A>>a^A>>b)&1;}
    if(cap<4){++stats[0];return;}
   }
   Pattern label{};int slot=0,next=3;
   for(int i=0;i<n;++i)if(p[i]==15)label[i]=slot++;
   for(int i=0;i<n;++i)if(i<p[i] && p[i]!=15){label[i]=next++;label[p[i]]=next++;}
   Ed G;
   for(int j=0;j<n;++j){auto [a,b]=E[j];G[j]=edge(label[a],label[b]);}
   for(int a=3,j=n;a<n;a+=2,++j)G[j]={a,a+1};
   Masks O,A;
   bool ok=certify(G,O,A);
   if(ok){
    for(int z=0;z<3;++z){
     DS d;int parity=0;
     for(int j=0;j<m;++j){
      auto [a,b]=G[j];
      if(O[z]>>j&1)parity^=(1<<a)|(1<<b);
      if((O[z]|A[z]|uu)>>j&1)d.join(a,b);
     }
     if(d.c!=1||parity!=(7^(1<<z)))throw logic_error("bad witness");
    }
    for(int j=0;j<m;++j){
     int degree=0;
     for(int z=0;z<3;++z)degree+=(O[z]>>j&1)?1:(((A[z]|uu)>>j&1)?2:0);
     if(degree>(j<n?2:4))throw logic_error("bad budget");
    }
   }
   ++stats[ok?1:2];
   cout<<(ok?"PASS":"FAIL");
   for(auto [a,b]:G)cout<<" "<<a<<","<<b;
   if(ok)for(int z=0;z<3;++z)cout<<" "<<O[z]<<","<<A[z];
   cout<<endl;
  };
  const auto match=[&](auto&& self,int S)->void{
   if(!S){visit();return;}
   int a=countr_zero((unsigned)S);S^=1<<a;
   for(int R=S&~near[a];R;R&=R-1){
    int b=countr_zero((unsigned)R);
    p[a]=b;p[b]=a;self(self,S^(1<<b));
   }
  };
  for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)for(int c=b+1;c<n;++c){
   p[a]=p[b]=p[c]=15;match(match,hu^((1<<a)|(1<<b)|(1<<c)));
  }
  total[K]=stats;
  for(int k:K)cerr<<k<<" ";
  cerr<<" reject "<<stats[0]<<" pass "<<stats[1]<<" failed "<<stats[2]<<endl;
 }

 if constexpr(n==13){
  const map<vector<int>,array<int,3>> expected={
   {{3,3,3,4},{16,27,0}},{{3,3,7},{48,136,0}},{{3,4,6},{101,274,0}},
   {{3,5,5},{34,111,0}},{{3,10},{212,905,0}},{{4,4,5},{59,137,0}},
   {{4,9},{229,833,0}},{{5,8},{139,673,0}},{{6,7},{136,657,0}},{{13},{640,3812,0}}
  };
  if(total!=expected)throw logic_error("thirteen-slot orbit accounting or failed certificate");
 }
 if constexpr(n==15){
  const map<vector<int>,array<int,3>> expected={
   {{3,3,3,3,3},{7,8,0}},{{3,3,3,6},{85,191,0}},{{3,3,4,5},{204,506,0}},
   {{3,3,9},{442,1576,0}},{{3,4,4,4},{117,226,0}},{{3,4,8},{838,2940,0}},
   {{3,5,7},{503,2276,0}},{{3,6,6},{301,1232,0}},{{3,12},{2390,12481,0}},
   {{4,4,7},{463,1400,0}},{{4,5,6},{637,2317,0}},{{4,11},{2452,11216,0}},
   {{5,5,5},{82,339,0}},{{5,10},{1481,8812,0}},{{6,9},{1346,8368,0}},
   {{7,8},{1196,7954,0}},{{15},{8021,57034,0}}
  };
  if(total!=expected)throw logic_error("fifteen-slot orbit accounting or failed certificate");
 }
}
