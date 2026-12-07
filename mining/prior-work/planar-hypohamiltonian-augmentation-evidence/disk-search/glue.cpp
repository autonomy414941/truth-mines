#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <tuple>
using namespace std;
using M=uint64_t;
M bit(int i){return M(1)<<i;}
int low(M m){return __builtin_ctzll(m);}
int pop(M m){return __builtin_popcountll(m);}
struct Graph {
 M adj[64]={};
 void add(int v,int w){adj[v]|=bit(w);adj[w]|=bit(v);}
 bool extend(int a,int v,M todo)const{
  if(!todo)return adj[v]&bit(a);
  M av=todo|bit(a)|bit(v), cand=adj[v]&todo;
  if(!cand||!(adj[a]&todo))return false;
  M forced=0;
  for(M m=todo;m;m&=m-1){
   int w=low(m);M nbr=adj[w]&av;
   if(pop(nbr)<2)return false;
   if(pop(nbr)==2&&(nbr&bit(v)))forced|=bit(w);
  }
  if(pop(forced)>1)return false;
  if(forced)cand=forced;
  while(cand){int w=low(cand);cand&=cand-1;if(extend(a,w,todo^bit(w)))return true;}
  return false;
 }
 bool cycle(M live)const{
  int a=-1,deg=100;
  for(M m=live;m;m&=m-1){int w=low(m),l=pop(adj[w]&live);if(l<2)return false;if(l<deg){a=w;deg=l;}}
  for(M m=adj[a]&live;m;m&=m-1){int w=low(m);if(extend(a,w,live^bit(a)^bit(w)))return true;}
  return false;
 }
};
int n,k,h,port[16],mPatch,D[20][20],degreeExt[16];
Graph ext;
M allExt,portMask;
struct Sig{
 int mid; vector<pair<int,int>> paths;
 bool operator<(const Sig& s)const{return tie(mid,paths)<tie(s.mid,s.paths);}
};
map<Sig,M> memo;
M extGood(int mid,vector<pair<int,int>> paths){
 Sig sk={mid,paths};auto it=memo.find(sk);if(it!=memo.end())return it->second;
 M live=allExt;
 for(int i=0;i<k;i++)if(mid&bit(i))live&=~bit(port[i]);
 Graph g=ext;int v=n;
 for(auto [a,b]:paths){g.add(port[a],v);g.add(port[b],v);live|=bit(v++);}
 M result=0;
 if(g.cycle(live))result|=1;
 for(M mm=allExt&~portMask;mm;mm&=mm-1){int x=low(mm);if(g.cycle(live^bit(x)))result|=bit(x+1);}
 return memo[sk]=result;
}
vector<M> neg,pos[64];int omit;M inside,available,pa[20];vector<pair<int,int>> paths;M allPatch;
void start(int after,M used,int mid,M mask);
void path(int a,int v,M used,int mid,M mask){
 if(v<k&&v!=a&&v>a){
  paths.emplace_back(a,v);start(a+1,used,mid,mask);paths.pop_back();
 }
 if(v<k&&v!=a)mid|=bit(v);
 for(M m=pa[v]&available&~used;m;m&=m-1){int w=low(m);path(a,w,used|bit(w),mid,mask|bit(D[v][w]));}
}
void start(int after,M used,int mid,M mask){
 if(!(inside&available&~used)){
  int passed=mid;
  if(omit>=0&&omit<k)passed|=bit(omit);
  M good=extGood(passed,paths);
  if(omit<0){
   if(good&1)neg.push_back(mask);
   for(M mm=good&~M(1);mm;mm&=mm-1)pos[low(mm)-1].push_back(mask);
  }else if(good&1)pos[omit<k?port[omit]:n+omit-k].push_back(mask);
 }
 for(int j=after;j<k;j++)if((available&~used)&bit(j))path(j,j,used|bit(j),mid,mask);
}
void minimal(vector<M>& a){
 sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
 sort(a.begin(),a.end(),[](M x,M y){return pop(x)<pop(y);});
 vector<M> b;for(M x:a){bool keep=true;for(M y:b){if(pop(y)>=pop(x))break;if((x&y)==y){keep=false;break;}}if(keep)b.push_back(x);}a.swap(b);
}
long long nodes=0,instances=0;M found;
bool search(M graph,M protect,const vector<vector<M>>& rows){
 nodes++;
 M split=0;int best=100;
 for(M clause:neg)if((graph&clause)==clause){M opts=clause&~protect;int d=pop(opts);if(!d)return false;if(d<best){split=opts;best=d;}if(d==1)break;}
 for(auto& row:rows){
  bool ok=false;for(M p:row)if((p&graph)==p){ok=true;break;}
  if(!ok)return false;
 }
 if(!split){found=graph;return true;}
 while(split){int j=low(split);split&=split-1;if(search(graph^bit(j),protect,rows))return true;protect|=bit(j);}
 return false;
}
bool process(const vector<pair<int,int>>& edges){
 ++instances;mPatch=edges.size();neg.clear();for(auto& a:pos)a.clear();fill(pa,pa+k+h,0);allPatch=bit(mPatch)-1;
 for(int i=0;i<mPatch;i++){auto [v,w]=edges[i];D[v][w]=D[w][v]=i;pa[v]|=bit(w);pa[w]|=bit(v);}
 inside=(bit(k+h)-1)^(bit(k)-1);
 for(omit=-1;omit<k+h;omit++){
  available=bit(k+h)-1;if(omit>=0)available^=bit(omit);
  start(0,0,0,0);
  if(omit<0){for(M m=allExt&~portMask;m;m&=m-1)if(pos[low(m)].empty())return false;}
  else if(pos[omit<k?port[omit]:n+omit-k].empty())return false;
 }
 minimal(neg);vector<vector<M>> rows;
 for(int i=0;i<n+h;i++){
  auto& a=pos[i];
  a.erase(remove_if(a.begin(),a.end(),[](M x){for(M y:neg){if((x&y)==y)return true;}return false;}),a.end());
  if(a.empty())return false;
  minimal(a);sort(a.begin(),a.end());if(find(rows.begin(),rows.end(),a)==rows.end())rows.push_back(a);
 }
 return search(allPatch,0,rows);
}
int main(int argc,char** argv){
 h=atoi(argv[2]);int ne;ifstream in(argv[1]);in>>n>>ne>>k;for(int i=0;i<k;i++){in>>port[i];portMask|=bit(port[i]);}
 allExt=bit(n)-1;for(int i=0,a,b;i<ne;i++){in>>a>>b;ext.add(a,b);}
 int count=0;
 while(cin>>ne){vector<pair<int,int>> base(ne);
  for(auto& e:base)cin>>e.first>>e.second;
  ++count;
  for(int rev:{1,-1})for(int j=0;j<k;j++){
   auto edges=base;
   for(auto& e:edges)for(int* x:{&e.first,&e.second})if(*x<k)*x=(k+rev*(*x)+j)%k;
   if(process(edges)){
    cout<<"FOUND patch "<<count<<" roots";for(int x=0;x<k;x++)cout<<" "<<port[x];cout<<" added";
    for(int i=0;i<ne;i++)if(found&bit(i)){auto [a,b]=edges[i];cout<<" "<<(a<k?port[a]:n+a-k)<<"-"<<(b<k?port[b]:n+b-k);}cout<<endl;return 0;
   }
  }
 }
 cout<<"empty "<<count<<" disks "<<instances<<" framed "<<memo.size()<<" signatures "<<nodes<<" search nodes"<<endl;
}
