// Exact necessary full-depth cycle screen with one possible extra auxiliary
// label. Unlike the pure signed-subset precheck, imposes both coordinate
// ultrametric closures and all ordinary caps throughout a simple cycle.
#include <array>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
constexpr int N=7,E=21,BIG=10000000, INF=1000000000, LO=-INF;
using M=array<int,E>;
using V=array<int,3>;
struct State{M z,w,ez,ew;};
struct Edge{int i,j,weight;V a;};
int ix[N][N];
Edge edge[E];
M upper;
int d[N]={0,0,0,0,1,6,80};
array<uint64_t,22> prefix_count{},accepted{};
array<int,22> es{},zv{},wv{};
vector<int> labels,walklabels;
vector<V> targets;
int start_aux=0;
uint64_t solved=0, cap_fail=0, depth_solved=0;
int maxlen=20;

M close(M m,int x,int y,int v){
  const auto old=m;
  auto get=[&](int i,int j){return i==j?INF:old[ix[i][j]];};
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
    const int idx=ix[i][j];
    m[idx]=max({old[idx],min({get(i,x),v,get(y,j)}),
                         min({get(i,y),v,get(x,j)})});
  }
  return m;
}

bool legal(const State& s){
  for(int f=0;f<E;f++){
    if(s.z[f]>s.ez[f]||s.w[f]>s.ew[f])return false;
    if(edge[f].i>0){
      const int sum=(s.z[f]&~1)+(s.w[f]&~1);
      if(sum>upper[f] || (sum==upper[f]&&((s.z[f]|s.w[f])&1))){
        cap_fail++;return false;
      }
    }else if(s.ez[f]!=INF && s.ew[f]!=INF &&
             s.ez[f]+s.ew[f] < upper[f])return false;
  }
  return true;
}
bool extend(State& s,int e,int a,int b){
  if(s.z[e]>a||s.w[e]>b)return false;
  s.ez[e]=a;s.ew[e]=b;
  const auto [i,j,_,v]=edge[e];
  s.z=close(s.z,i,j,a); s.w=close(s.w,i,j,b);
  return legal(s);
}

struct Help{int edge, site_end;};
bool supported(const State&s,unsigned used,bool left,int ei,int i,int L){
  const M &M0=left?s.z:s.w;
  const M &ex=left?s.ez:s.ew;
  for(int f:labels)if(f!=ei && (used>>f&1) && ex[f]==L)
    for(int j:{edge[f].i,edge[f].j})if(i==j || M0[ix[i][j]]>L)
      return true;
  return false;
}
vector<pair<State,int>> choices(const State& s,unsigned used,bool left,int ei,int i,int L){
  vector<pair<State,int>> out;
  for(int f:labels)if(f!=ei){
    const int other=edge[f].weight-L;
    if((used>>f&1) && (left?s.ez[f]:s.ew[f])!=L)continue;
    State A=s;
    if(!(used>>f&1) && !extend(A,f,left?L:other,left?other:L)) continue;
    for(int j:{edge[f].i,edge[f].j}){
      State B=A;
      if(i!=j){
        if(left) B.z=close(A.z,i,j,L+1);
        else B.w=close(A.w,i,j,L+1);
      }
      if(legal(B))out.emplace_back(B,f);
    }
  }
  return out;
}
bool local(const State&s,unsigned used){
  for(int e:labels) if(used>>e&1)
    for(int i:{edge[e].i,edge[e].j})
      for(bool left:{false,true}){
        int L=left?s.ez[e]:s.ew[e];
        if(!supported(s,used,left,e,i,L) && choices(s,used,left,e,i,L).empty())
          return false;
      }
  return true;
}

uint64_t refinements=0;
bool complete(const State&s,unsigned used){
  refinements++;
  vector<pair<State,int>> best;
  bool needed=false;
  for(int e:labels) if(used>>e&1)
    for(int i:{edge[e].i,edge[e].j})
      for(bool left:{false,true}){
        int L=left?s.ez[e]:s.ew[e];
        if(!supported(s,used,left,e,i,L)){
          auto any=choices(s,used,left,e,i,L);
          if(any.empty())return false;
          if(!needed||any.size()<best.size())best=move(any);
          needed=true;
        }
      }
  if(!needed)return true;
  for(auto &[r,added]:best)if(complete(r,used|(1u<<added))) return true;
  return false;
}


int ct_by_len[22]={},site_by_len[22]={}; uint64_t calls=0;
int first=0,maxordinary=14; uint64_t selected_counts=0;
bool used_vertex(int a,bool left,int len){
  for(int j=0;j<len;j++)if(a==(left?zv[j]:wv[j]))return true;
  return false;
}
void dfs_ordinary(const State&s,int n,unsigned mask,bool hasfree){
  ++calls;
  if(n>=maxordinary)return;
  const bool plus=n%2==0;
  const int cur=plus?zv[n-1]:wv[n-1];
  if(plus&&n+1==maxordinary)return;
  for(int e=first+1;e<E;e++)if(edge[e].i>0&&!(mask>>e&1)){
    const auto &ed=edge[e];
    const int a=plus?cur:ed.weight-cur,b=plus?ed.weight-cur:cur;
    const int j=plus?b:a;
    const bool terminal=!plus&&j==0;
    if(!terminal&&used_vertex(j,!plus,n))continue;
    const bool gofree=hasfree||ed.j>=4;
    if(terminal&&!gofree)continue;
    State r=s;
    if(!extend(r,e,a,b))continue;
    es[n]=e;zv[n]=a;wv[n]=b;
    auto nm=mask|(1u<<e);
    if(terminal){
      ++ct_by_len[n+1];
      if(local(r,nm)){
        ++site_by_len[n+1];
        if(complete(r,nm)&&selected_counts++<3){
          cout<<"ordinary example";
          for(int k=0;k<=n;k++)cout<<" "<<(k%2?"-":"+")<<edge[es[k]].i<<edge[es[k]].j;
          cout<<endl;
        }
      }
    }else dfs_ordinary(r,n+1,nm,gofree);
  }
}
int main(int argc,char**argv){
  if(argc>=4)for(int j=0;j<3;j++)d[j+4]=atoi(argv[j+1]);
  else return 2;
  if(!(0<d[4]&&d[4]<d[5]&&d[5]<d[6]&&d[6]<10000))return 2;
  int k=0;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
    ix[i][j]=ix[j][i]=k;
    edge[k]={i,j,i==0?-BIG-2*d[j]:2*BIG+4*(d[i]+d[j]),V{}};
    upper[k]=edge[k].weight;
    if(argc==4||i>0||j<=3)labels.push_back(k);
    k++;
  }
  for(first=0;first<E;first++)if(edge[first].i>0){
    State s;s.z.fill(LO);s.w.fill(LO);s.ez.fill(INF);s.ew.fill(INF);
    assert(extend(s,first,0,edge[first].weight));
    es[0]=first;zv[0]=0;wv[0]=edge[first].weight;
    dfs_ordinary(s,1,1u<<first,edge[first].j>=4);
  }
  for(int n=2;n<=maxordinary;n+=2)cout<<n<<" "<<ct_by_len[n]<<" "<<site_by_len[n]<<'\n';
  cout<<"calls "<<calls<<" complete "<<selected_counts<<" cap-prunes "<<cap_fail<<'\n';
}
