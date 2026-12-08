#include "ham.h"
#include <unordered_map>
#include <set>
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
using Pair=pair<int,int>;
int n,h,k,pp[20],need[20],word[36],L,platform[36],extnum,extras=0,cap=8,base[10][10];
M all,outerFull,nei[10],good;Graph g;
long long tested=0,nonham=0,ndel=0;int best=70;
vector<Pair> cover[8][1024];vector<vector<Pair>> cvs[9];
unordered_map<M,M> signatures;
M signature(int* pairs,int sz){
 sort(pairs,pairs+sz);M key=0;for(int i=0;i<sz;i++)key=key*256+pairs[i]+1;
 auto it=signatures.find(key);if(it!=signatures.end())return it->second;
 Graph G=g;M live=all,ends=0;int d=n;
 for(int j=0;j<sz;j++){int v=pp[pairs[j]/k],w=pp[pairs[j]%k];G.add(d,v);G.add(d,w);ends|=bit(v)|bit(w);live|=bit(d++);}
 M mask=G.cycle(live)?outerFull:0;
 for(M m=all&~ends;m;m&=m-1){int v=low(m);if(G.cycle(live^bit(v)))mask|=bit(v);}
 return signatures[key]=mask;
}
int selected[12];
void join(const vector<Pair>& C,int pos,M stop){
 if(good&stop)return;
 if(pos==(int)C.size()){
  int s[12];copy(selected,selected+pos,s);good|=signature(s,pos);return;
 }
 auto [x,y]=C[pos];
 for(M m=nei[x];m;m&=m-1){
  int a=low(m);
  for(M l=nei[y]&~bit(a);l;l&=l-1){int b=low(l);if(x==y&&a>b)continue;
   int edge=min(a,b)*k+max(a,b);bool rep=false;for(int j=0;j<pos;j++)if(selected[j]==edge)rep=true;
   if(rep)continue;selected[pos]=edge;join(C,pos+1,stop);
  }
 }
}
void covers(const vector<Pair>& E,int omit){
 auto& coll=cvs[omit+1];coll.clear();set<vector<Pair>> seen;
 for(M m=0;m<bit(E.size());m++){
  int deg[12]={},p[12];for(int i=0;i<h;i++)p[i]=i;bool ok=true;
  auto root=[&](int u){while(u!=p[u])u=p[u];return u;};
  for(M m2=m;m2;m2&=m2-1){auto [a,b]=E[low(m2)];int u=root(a),v=root(b);if(a==omit||b==omit||u==v||++deg[a]>2||++deg[b]>2){ok=false;break;}p[u]=v;}
  if(!ok)continue;
  map<int,vector<int>> groups;
  for(int i=0;i<h;i++)if(i!=omit)for(int j=deg[i];j<2;j++)groups[root(i)].push_back(i);
  vector<Pair> C;for(auto& item:groups){auto s=item.second;C.emplace_back(s[0],s[1]);}
  sort(C.begin(),C.end());if(seen.insert(C).second)coll.push_back(C);
 }
}

long long nonunique=0, pruned=0, grown=0;
int demand[12], surplus[12], legs[20];
set<array<M,5>> handled;
Graph fullgraph(){
 Graph cp=g;
 for(int i=0;i<h;i++){
  for(int j=0;j<i;j++)if(base[i][j])cp.add(n+i,n+j);
  for(M m=nei[i];m;m&=m-1)cp.add(n+i,pp[low(m)]);
 }
 return cp;
}
bool planar(){
 auto cp=fullgraph();
 boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS> p(n+h);
 for(int i=0;i<n+h;i++)for(int j=0;j<i;j++)if(cp.adj[i]&bit(j))boost::add_edge(i,j,p);
 return boost::boyer_myrvold_planarity_test(p);
}
M test(int removed,M stop){
 good=0;for(auto& c:cvs[removed+1]){join(c,0,stop);if(good&stop)break;}return good;
}
void grow(const vector<Pair>& possible){
 grown++;
 array<M,5> key{};copy(nei,nei+h,key.begin());if(!handled.insert(key).second){nonunique++;return;}
 M old=test(-1,outerFull);
 if(old&outerFull)return;
 int bad=n-pop(old&all);
 vector<int> inner;
 for(int i=0;i<h;i++)if(!(test(i,outerFull)&outerFull)){bad++;inner.push_back(i);}
 if(bad<best){best=bad;cout<<"defects "<<best<<" at growth "<<grown<<endl;}
 if(!bad){
  if(!planar())return;
  auto cg=fullgraph();cout<<"SOLUTION "<<n+h;
  for(int i=0;i<n+h;i++)for(int j=0;j<i;j++)if(cg.adj[i]&bit(j))cout<<" "<<i<<"-"<<j;
  cout<<endl;exit(0);
 }
 vector<Pair> ok;
 for(auto edge:possible){
  auto [v,p]=edge;if(nei[v]&bit(p))continue;
  nei[v]|=bit(p);
  if(!(test(-1,outerFull)&outerFull)&&planar())ok.push_back(edge);
  nei[v]^=bit(p);
 }
 if(ok.empty())return;
 for(auto [v,p]:ok)nei[v]|=bit(p);
 bool viable=true;
 for(M miss=all&~old;miss&&viable;miss&=miss-1){
  M t=bit(low(miss));viable=(test(-1,t)&t)!=0;
 }
 for(int i:inner)if(viable)viable=(test(i,outerFull)&outerFull)!=0;
 for(auto [v,p]:ok)nei[v]^=bit(p);
 if(!viable){pruned++;return;}
 // All choices remain available in every branch, so a visited state can be skipped globally.
 for(auto [v,p]:ok){nei[v]|=bit(p);grow(ok);nei[v]^=bit(p);}
}
void eval(){
 tested++;
 if(test(-1,outerFull)&outerFull)return;
 nonham++;
 vector<Pair> poss;for(int i=0;i<h;i++)for(int p=0;p<k;p++)if(!(nei[i]&bit(p)))poss.emplace_back(i,p);
 grow(poss);
}
void fillports(int at,int j,int count){
 if(at==L){
  for(int p=j+1;p<k;p++)if(need[p])return;
  eval();return;
 }
 int v=word[at];
 for(int p=j;p<k;p++){
  if(p>j+1&&need[p-1])break;
  if(at==0&&p!=0)break;
  if((p==j&&count==cap)||(nei[v]&bit(p)))continue;
  if(surplus[v]&&(!need[p]||legs[p]))continue;
  if(p==j&&at&&surplus[word[at-1]])continue;
  nei[v]|=bit(p);legs[p]++;fillports(at+1,p,p==j?count+1:1);legs[p]--;nei[v]^=bit(p);
 }
}
int main(int argc,char**argv){
 ifstream in(argv[1]);int E;in>>n>>E>>k;for(int i=0;i<k;i++)in>>pp[i];for(int i=0,a,b;i<E;i++){in>>a>>b;g.add(a,b);}
 for(int j=0;j<k;j++)need[j]=pop(g.adj[pp[j]])<3;
 if(!need[0]){cerr<<"first port must be mandatory\n";return 2;}
 all=bit(n)-1;outerFull=bit(n);
 vector<Pair> prev;
 while(cin>>h>>E){
  vector<Pair> edges(E);for(auto& e:edges)cin>>e.first>>e.second;
  if(edges!=prev){prev=edges;handled.clear();for(auto& x:base)fill(x,x+10,0);for(auto [a,b]:edges)base[a][b]=base[b][a]=1;for(int i=-1;i<h;i++)covers(edges,i);}
  cin>>L;for(int i=0;i<L;i++)cin>>word[i];for(int i=0;i<h;i++){
    int deg=0;for(int j=0;j<h;j++)deg+=base[i][j];
    surplus[i]=count(word,word+L,i)>max(0,3-deg);
  }
  fillports(0,0,0);
 }
 cout<<"complete tested "<<tested<<" nonham "<<nonham<<" signatures "<<signatures.size()<<" best "<<best<<" growth "<<grown<<" rejected "<<pruned<<endl;
}
