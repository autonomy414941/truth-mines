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
int order[64];
struct Graph {
 M adj[64]={};
 void add(int v,int w){adj[v]|=bit(w);adj[w]|=bit(v);}
 bool extend(int a,int v,M todo)const{
  if(!todo){if(adj[v]&bit(a)){order[0]=v;return true;}return false;}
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
  while(cand){int w=low(cand);cand&=cand-1;if(extend(a,w,todo^bit(w))){order[pop(todo)]=v;return true;}}
  return false;
 }
 bool cycle(M live)const{
  int a=-1,deg=100;
  for(M m=live;m;m&=m-1){int w=low(m),l=pop(adj[w]&live);if(l<2)return false;if(l<deg){a=w;deg=l;}}
  for(M m=adj[a]&live;m;m&=m-1){int w=low(m);if(extend(a,w,live^bit(a)^bit(w))){order[pop(live)-1]=a;return true;}}
  return false;
 }
};
