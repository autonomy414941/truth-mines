// Exact necessary full-depth cycle screen with one possible extra auxiliary
// label. Unlike the pure signed-subset precheck, imposes both coordinate
// ultrametric closures and all ordinary caps throughout a simple cycle.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
constexpr int N=7,E=21,BIG=1000000, INF=100000000, LO=-INF;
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

bool used_vertex(int a,bool left,int len){
  for(int j=0;j<len;j++)
    if(a==(left?zv[j]:wv[j]))return true;
  return false;
}

bool odd(int k){return k%2!=0;}
bool viable(V sums,V aux,unsigned used,int len,int qaux){
  int maxup[3]{},maxdn[3]{};
  int plus=(maxlen-len+1)/2,minus=(maxlen-len+1)/2;
  int freeaux=0;
  for(int e:walklabels)if(!(used>>(e)&1)){
    if(!edge[e].i)freeaux++;
    for(int j=0;j<3;j++){
      maxup[j]+=edge[e].a[j];
      maxdn[j]+=edge[e].a[j];
    }
  }
  if(abs(qaux)>freeaux)return false;
  for(int j=0;j<3;j++){
    maxup[j]=min(maxup[j], plus);
    maxdn[j]=min(maxdn[j], minus);
  }
  for(V tgt:targets){
    bool ok=true;
    for(int j=0;j<3;j++){
      if(odd(tgt[j])){
        if(j+4<start_aux){ok=false;break;}
        int lo=(tgt[j]+(aux[j]?aux[j]:-1))/2;
        int hi=(tgt[j]+(aux[j]?aux[j]:1))/2;
        if(hi<sums[j]-maxdn[j]||lo>sums[j]+maxup[j]){ok=false;break;}
      }else{
        const int v=tgt[j]/2;
        if(aux[j]||v<sums[j]-maxdn[j]||v>sums[j]+maxup[j]){ok=false;break;}
      }
    }
    if(ok)return true;
  }
  return false;
}
bool free_cycle(V sums,V aux) {
  int val=0;
  for(int j=0;j<3;j++)val+=(2*sums[j]-aux[j])*d[j+4];
  return val==0;
}
void print(int n) {
  cout<<"depth-compatible free-aux cycle";
  for(int i=0;i<n;i++){
    const auto& e=edge[es[i]];
    cout<<" "<<(i%2?"-":"+")<<e.i<<e.j<<"["<<zv[i]<<","<<wv[i]<<"]";
  }
  cout<<endl;
}

void dfs(const State& s,int n,unsigned used,int qaux,V sums,V aux){
  ++prefix_count[n];
  if(n>=maxlen || !viable(sums,aux,used,n,qaux))return;
  const bool plus=(n%2)==0;
  int endpoint=plus?zv[n-1]:wv[n-1];
  for(int e:walklabels)if(!(used>>e &1)){
    const auto& ed=edge[e];
    const int a=plus?endpoint:ed.weight-endpoint;
    const int b=plus?ed.weight-endpoint:endpoint;
    const int q=plus?b:a;
    const bool terminal=!plus&&q==0;
    if(!terminal && used_vertex(q,!plus,n))continue;
    if(terminal && n+1<4)continue;
    int ax=qaux + (ed.i==0?(plus?1:-1):0);
    if(terminal&&ax)continue;
    V t=sums;for(int j=0;j<3;j++)t[j]+=(plus?1:-1)*ed.a[j];
    V v=aux;if(ed.i==0&&ed.j>=4)v[ed.j-4]=plus?1:-1;
    if(terminal && !free_cycle(t,v))continue;
    State r=s;
    if(!extend(r,e,a,b))continue;
    accepted[n+1]++;
    es[n]=e;zv[n]=a;wv[n]=b;
    if(terminal){
      ++depth_solved;
      if(local(r,used|(1u<<e)) && complete(r,used|(1u<<e))){
        print(n+1);++solved;
        if(solved>=10)return;
      }
    }else dfs(r,n+1,used | (1u<<e),ax,t,v);
    if(solved>=10)return;
  }
}
int main(int argc,char**argv){
  if(argc==4)for(int j=0;j<3;j++)d[j+4]=atoi(argv[j+1]);
  else if(argc!=1)return 2;
  if(!(0<d[4] && d[4]<d[5] && d[5]<d[6] && d[6]<1000))return 2;
  array<bool,3> use{};
  for(int a=-11;a<=11;a++)for(int b=-11;b<=11;b++)for(int c=-11;c<=11;c++){
    if(a*d[4]+b*d[5]+c*d[6] || !(odd(a)||odd(b)||odd(c)))continue;
    targets.push_back({a,b,c});
    for(int j=0;j<3;j++)use[j]=use[j]||odd(V{a,b,c}[j]);
  }
  int k=0;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
    ix[i][j]=ix[j][i]=k;
    V a{};
    if(i>0){
      if(i>=4) a[i-4]++;
      if(j>=4) a[j-4]++;
    }
    edge[k]={i,j,i==0? -BIG-2*d[j] : 2*BIG+4*(d[i]+d[j]),a};
    upper[k]=edge[k].weight;
    if(i>0||j<=3||use[j-4])labels.push_back(k);
    k++;
  }
  cout<<d[4]<<","<<d[5]<<","<<d[6]<<" coefficient vectors "<<targets.size()<<endl;
  maxlen=int(labels.size())&~1;
  for(int j=4;j<=6;j++)if(use[j-4]){
    walklabels.clear();
    for(int e:labels)if(edge[e].i>0||edge[e].j<=3||edge[e].j>=j)walklabels.push_back(e);
    State S;S.z.fill(LO);S.w.fill(LO);S.ez.fill(INF);S.ew.fill(INF);
    const int e=ix[0][j];start_aux=j;
    extend(S,e,0,edge[e].weight);
    es[0]=e;zv[0]=0;wv[0]=edge[e].weight;
    V aux{};aux[j-4]=1;
    dfs(S,1,1u<<e,1,V{},aux);
  }
  for(int i=1;i<=maxlen;i++)if(prefix_count[i]||accepted[i])
    cout<<i<<" prefixes "<<prefix_count[i]<<" accepted "<<accepted[i]<<'\n';
  cout<<"free-aux examples "<<solved<<" depth-closed "<<depth_solved<<" site refinements "<<refinements<<" cap-prunes "<<cap_fail<<endl;
  return 0;
}
