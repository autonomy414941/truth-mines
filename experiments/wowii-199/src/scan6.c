// Input: graph6 of connected graphs (n <= 11). For every graph without a Hamiltonian path computes
//   kappa, tree, alpha, pc (path cover number, via: pc <= p iff G join K_{p-1} is traceable),
//   sc = max over S of c(G-S)-|S|  (scattering number),
//   incr = 1 if some vertex v has pc(G-v) = pc(G)+1.
// Output per non-traceable graph: "g6 n kappa tree alpha pc sc incr".
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int u32;
static unsigned short ends[1<<16];
static int traceable(int n,const u32*adj){
  u32 full=(1u<<n)-1;
  for(int v=0;v<n;v++) ends[1u<<v]=1u<<v;
  for(u32 m=1;m<=full;m++){
    if((m&(m-1))==0) continue;
    u32 e=0,r=m;
    while(r){int v=__builtin_ctz(r); r&=r-1; if(ends[m^(1u<<v)]&adj[v]) e|=1u<<v;}
    ends[m]=e;
  }
  return ends[full]!=0;
}
static int pathcover(int n,const u32*adj0,u32 keep){   // pc of the subgraph induced by keep
  int idx[16], nn=0; u32 adj[16];
  for(int v=0;v<n;v++) if(keep>>v&1) idx[v]=nn++;
  for(int p=1;;p++){
    int N=nn+p-1; if(N>16) return p;   /* lower bound only (does not occur for the cases of interest) */
    memset(adj,0,sizeof adj);
    for(int v=0;v<n;v++) if(keep>>v&1){u32 a=adj0[v]&keep; while(a){int w=__builtin_ctz(a); a&=a-1; adj[idx[v]]|=1u<<idx[w];}}
    for(int j=nn;j<N;j++){ for(int i=0;i<N;i++) if(i!=j){adj[j]|=1u<<i; adj[i]|=1u<<j;} }
    if(traceable(N,adj)) return p;
  }
}
static int comps(const u32*adj,u32 m){int c=0; while(m){u32 seen=m&-m, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nw=adj[v]&m&~seen; seen|=nw; fr|=nw;} m&=~seen; c++;} return c;}
int main(void){
  char line[256]; u32 adj[16];
  while(fgets(line,sizeof line,stdin)){
    int len=strlen(line); while(len && (line[len-1]=='\n'||line[len-1]=='\r')) line[--len]=0;
    if(!len) continue;
    int n=line[0]-63; memset(adj,0,sizeof adj); int bit=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){int byte=line[1+bit/6]-63; if(byte&(32>>(bit%6))){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++;}
    if(traceable(n,adj)) continue;
    u32 full=(1u<<n)-1; int t=0,a=0,k=n-1,sc=-99;
    for(u32 m=1;m<=full;m++){
      int c=comps(adj,m); int pc=__builtin_popcount(m);
      int e=0; u32 r=m; while(r){int v=__builtin_ctz(r); r&=r-1; e+=__builtin_popcount(adj[v]&m);} e/=2;
      if(c==1 && e==pc-1 && pc>t) t=pc;
      if(e==0 && pc>a) a=pc;
      if(c>1 && n-pc<k) k=n-pc;
      if(m!=full && c-(n-pc)>sc) sc=c-(n-pc);
    }
    int p=pathcover(n,adj,full); int incr=0;
    if(k>=2) for(int v=0;v<n && !incr;v++) if(pathcover(n,adj,full&~(1u<<v))==p+1) incr=1;
    if(k<2) incr=-1;
    printf("%s %d %d %d %d %d %d %d\n",line,n,k,t,a,p,sc,incr);
  }
  return 0;
}
