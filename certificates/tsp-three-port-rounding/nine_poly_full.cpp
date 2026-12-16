#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using S=long long;
using A=array<S,33>;
using K=pair<S,A>;
const int N=9;
struct V { S d; A a; U s,t; };
vector<pair<int,int>> E;
vector<U> D,C;
vector<int> B;
bool fixed(int a,int b){return a>=3 && (a-3)%2==0 && b==a+1;}
struct H {size_t operator()(const pair<U,U>& p) const { U b=p.second*0x9e3779b97f4a7c15ULL+p.first; b=(b^(b>>30))*0xbf58476d1ce4e5b9ULL;return b^(b>>27); }};
unordered_map<pair<U,U>,bool,H> cache;
vector<U> rows(U t){
 vector<U> R=D;
 while(t){int j=countr_zero(t); R.push_back(C[j]);t&=t-1;}
 return R;
}
int rank2(U s,const vector<U>& R){
 U b[33]={}; int k=0;
 for(U x:R) {
  x&=s;
  while(x){int j=countr_zero(x);if(b[j])x^=b[j];else{b[j]=x;++k;break;}}
 }return k;
}
S powmod(S v,S n,S p){ S r=1;for(;n;n>>=1,v=v*v%p)if(n&1)r=r*v%p;return r;}
int rankmod(U s,const vector<U>& R,S p,int stop){
 S x[64][33]; int m=0,n=0; int c[33];
 while(s){ c[n++]=countr_zero(s);s&=s-1;}
 for(U row:R){for(int j=0;j<n;++j)x[m][j]=row>>c[j]&1;++m;}
 int rr=0;
 for(int j=0;j<n && rr<m;++j){
  int i=rr;while(i<m&&!x[i][j])++i;
  if(i==m)continue;
  for(int k=j;k<n;++k)swap(x[i][k],x[rr][k]);
  S iv=powmod(x[rr][j],p-2,p);
  for(int i=rr+1;i<m;++i)if(x[i][j]){
   S f=x[i][j]*iv%p;
   for(int k=j+1;k<n;++k)x[i][k]=(x[i][k]+p-f*x[rr][k]%p)%p;
  }
  if(++rr==stop)return rr;
 }return rr;
}
bool adjacent(U s,U t){
 int aim=popcount(s)-1;
 if(aim>N+popcount(t))return false;
 auto k=make_pair(s,t);
 auto f=cache.find(k);
 if(f!=cache.end())return f->second;
 auto R=rows(t);
 bool ans=rank2(s,R)>=aim||rankmod(s,R,1000000007,aim)>=aim||rankmod(s,R,1000000009,aim)>=aim;
 // The product of the two odd primes exceeds 8^(33/2), the Hadamard bound.
 if(cache.size()<3000000)cache[k]=ans;
 return ans;
}
S eval(const V& v,U c){S x=0;while(c){int j=countr_zero(c);x+=v.a[j];c&=c-1;}return x;}
U sm(const A&a){U u=0;for(int i=0;i<33;++i)if(a[i])u|=U(1)<<i;return u;}
void canon(V& v){
 S g=v.d;
 for(S x:v.a)g=gcd(g,x);
 if(g>1){v.d/=g;for(S& x:v.a)x/=g;}
}
S mul(S a,S b){S r;if(__builtin_mul_overflow(a,b,&r))throw overflow_error("mul");return r;}
S add(S a,S b){S r;if(__builtin_add_overflow(a,b,&r))throw overflow_error("add");return r;}
V split(const V&a,const V&b,S h,S j,int k){
 // h/2a.d and j/2b.d are positive distances; denominator cancels.
 V w={add(mul(j,a.d),mul(h,b.d)),{},a.s|b.s,(a.t&b.t)|(U(1)<<k)};
 for(int i=0;i<33;++i)w.a[i]=add(mul(j,a.a[i]),mul(h,b.a[i]));
 canon(w);return w;
}
int main(int argc,char**argv){
 for(int a=0;a<N;++a)for(int b=a+1;b<N;++b)if(!fixed(a,b))E.emplace_back(a,b);
 if(E.size()!=33)throw logic_error("size");
 for(int a=0;a<N;++a){U w=0;for(int j=0;j<33;++j)if(E[j].first==a||E[j].second==a)w|=U(1)<<j;D.push_back(w);}
 // The four-cut reduction is proved in nine-full-proof.md.
 set<pair<int,U>> cs;
 for(int m: {7, (1<<3)|(1<<4)|(1<<5)|(1<<6),
              (1<<3)|(1<<4)|(1<<7)|(1<<8),
              (1<<5)|(1<<6)|(1<<7)|(1<<8)}){
  U row=0;
  for(int j=0;j<33;++j){auto [a,b]=E[j];if((m>>a&1)&&(m>>b&1))row|=U(1)<<j;}
  cs.emplace(m==7?1:2,row);
 }
 for(auto [b,c]:cs){B.push_back(b);C.push_back(c);}
 if(C.size()!=4)throw logic_error("cut count");
 int Ix[9][9];
 for(int a=0;a<N;++a)for(int b=0;b<N;++b)Ix[a][b]=-1;
 for(int j=0;j<33;++j){auto [a,b]=E[j];Ix[a][b]=Ix[b][a]=j;}
 map<K,V> all;
 array<int,N> p; iota(p.begin(),p.end(),0);
 do{
  for(vector<int> pattern: vector<vector<int>>{{9},{7,2},{5,2,2},{3,3,3},{3,2,2,2}}){
   V v={2,{},0,0};int a=0;bool bad=false;
   for(int k:pattern){
    for(int i=0;i<(k==2?1:k);++i){
     int j=Ix[p[a+i]][p[a+(i+1)%k]];
     if(j<0){bad=true;break;}
     v.a[j]=k==2?2:1;
    }
    if(bad)break;
    a+=k;
   }
   if(!bad){v.s=sm(v.a);all[{v.d,v.a}]=v;}
  }
 }while(next_permutation(p.begin(),p.end()));
 vector<V> vs;for(auto& [_,v]:all)vs.push_back(v);
 all.clear();
 if(vs.size()!=18420)throw logic_error("initial vertex count");
 cerr<<"initial "<<vs.size()<<endl;
 if(argc!=2)throw invalid_argument("usage: nine_poly_full output.tsv");
 int stop=4;
 for(int k=0;k<stop;++k){
  map<K,V> N;
  vector<pair<V,S>> L,R;
  for(V v:vs){
   S h=mul(B[k],v.d)-2*eval(v,C[k]);
   if(h>0)L.emplace_back(v,h);
   if(h<0)R.emplace_back(v,-h);
   if(!h)v.t|=U(1)<<k;
   if(h>=0)N[{v.d,v.a}]=v;
  }
  size_t newpts=0;
  for(const auto& [b,j]:R)for(const auto& [a,h]:L){
   if(adjacent(a.s|b.s,a.t&b.t)){
    V w=split(a,b,h,j,k);auto [it,true_]=N.emplace(K{w.d,w.a},w);
    if(!true_ && (it->second.s!=w.s||it->second.t!=w.t))throw logic_error("inconsistent labels");
    newpts+=true_;
   }
  }
  vs.clear();for(auto& [_,v]:N)vs.push_back(v);
  map<S,size_t> hist;for(auto& v:vs)++hist[v.d];
  const size_t expected[]={27696,39576,51264,62760};
  if(vs.size()!=expected[k])throw logic_error("sweep vertex count");
  cerr<<k+1<<" vertices "<<vs.size()<<" new "<<newpts<<" inside "<<L.size()<<" outside "<<R.size()<<" cache "<<cache.size()<<" denom";
  for(auto [d,h]:hist)cerr<<" "<<d<<":"<<h;
  cerr<<endl;
  if(cache.size()>2000000)cache.clear();
 }
 {
  ofstream f(argv[1]);
  if(!f)throw logic_error("cannot open output");
  for(auto& v:vs){
   f<<v.d;for(auto a:v.a)f<<"\t"<<a;f<<"\n";
  }
 }
}
