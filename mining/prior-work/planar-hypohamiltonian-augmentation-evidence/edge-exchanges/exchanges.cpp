#include "ham.h"
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#include <deque>
#include <set>
#include <string>
using BG=boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS>;
int N,allow,limit;
long long tests=0,plan=0,interesting=0;
set<string> known;
deque<Graph> pending;
void remove_edge(Graph &g,int a,int b){g.adj[a]^=bit(b);g.adj[b]^=bit(a);}
string key(const vector<vector<int>>& rows){
 string best;
 for(int a=0;a<N;a++)for(int b:rows[a])for(int orient:{1,-1}){
  vector<int> id(N,-1),prev(N),queue;id[a]=0;prev[a]=b;queue.push_back(a);string s;
  for(size_t i=0;i<queue.size();i++){
   int v=queue[i],d=rows[v].size();int pos=find(rows[v].begin(),rows[v].end(),prev[v])-rows[v].begin();
   for(int k=0;k<d;k++){
    int w=rows[v][(pos+orient*k+d)%d];
    if(id[w]<0){id[w]=queue.size();prev[w]=v;queue.push_back(w);}
    s+=char(id[w]+1);
   }s+=char(0);
   if(!best.empty()&&s.compare(0,s.size(),best,0,s.size())>0)break;
  }if(queue.size()==(size_t)N&&(best.empty()||s<best)&&s.size()==(size_t)(N+ [&](){int c=0;for(auto &row:rows)c+=row.size();return c;}()))best=s;
 }
 return best;
}
void consider(const Graph& g){
 tests++;
 BG b(N);for(int i=0;i<N;i++)for(M m=g.adj[i]&(bit(i)-1);m;m&=m-1)boost::add_edge(i,low(m),b);
 vector<vector<BG::edge_descriptor>> emb(N);
 if(!boost::boyer_myrvold_planarity_test(boost::boyer_myrvold_params::graph=b,boost::boyer_myrvold_params::embedding=&emb[0]))return;
 plan++;M live=bit(N)-1;if(g.cycle(live))return;
 int miss=0;for(int i=0;i<N;i++)if(!g.cycle(live^bit(i))&&++miss>allow)return;
 interesting++;
 if(!miss){cout<<"FOUND "<<N;for(int i=0;i<N;i++)for(M m=g.adj[i]&(bit(i)-1);m;m&=m-1)cout<<" "<<i<<"-"<<low(m);cout<<endl;exit(0);}
 vector<vector<int>> rot(N);for(int i=0;i<N;i++)for(auto edge:emb[i]){int x=source(edge,b),y=target(edge,b);rot[i].push_back(x+y-i);}
 if(known.insert(key(rot)).second)pending.push_back(g);
}
void neighbors(const Graph&g){
 vector<pair<int,int>> ed;
 for(int i=0;i<N;i++)for(M m=g.adj[i]&(bit(i)-1);m;m&=m-1)ed.emplace_back(i,low(m));
 if(ed.size()<60)for(int a=0;a<N;a++)for(int b=0;b<a;b++)if(!(g.adj[a]&bit(b))){Graph h=g;h.add(a,b);consider(h);}
 for(int e=0;e<(int)ed.size();e++){auto [a,b]=ed[e];
 if(pop(g.adj[a])>3&&pop(g.adj[b])>3){Graph h=g;remove_edge(h,a,b);consider(h);}
  for(int f=0;f<e;f++){auto [c,d]=ed[f];if(c==a||c==b||d==a||d==b)continue;
   for(int flip:{0,1}){
    if(!((g.adj[a]&bit(c))||(g.adj[b]&bit(d)))){Graph h=g;remove_edge(h,a,b);remove_edge(h,c,d);h.add(a,c);h.add(b,d);consider(h);}swap(c,d);
   }
  }
  for(int flip:{0,1}){
   if(pop(g.adj[b])>3)for(int c=0;c<N;c++)if(c!=a&&!(g.adj[a]&bit(c))){Graph h=g;remove_edge(h,a,b);h.add(a,c);consider(h);}
   swap(a,b);
  }
 }
}
int main(int argc,char**argv){
 N=atoi(argv[1]);allow=atoi(argv[2]);limit=atoi(argv[3]);int n,m,f;
 while(cin>>n>>m>>f){Graph g;for(int j=0,a,b;j<m;j++){cin>>a>>b;g.add(a,b);}for(int j=0;j<f;j++){int k,v;cin>>k;while(k-->0)cin>>v;}if(n==N)consider(g);}
 for(int h=0;!pending.empty()&&h<limit;h++){auto g=pending.front();pending.pop_front();neighbors(g);
  if(h%5==0||pending.empty())cout<<"processed "<<h+1<<" reached "<<known.size()<<" pending "<<pending.size()<<" tested "<<tests<<" planar "<<plan<<endl;
 }
 cout<<"end reached "<<known.size()<<" pending "<<pending.size()<<" tested "<<tests<<" planar "<<plan<<" near hits "<<interesting<<endl;
}