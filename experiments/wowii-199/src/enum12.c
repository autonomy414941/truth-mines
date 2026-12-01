// Graphs on r+q vertices consisting of an arbitrary graph on R (r vertices, read as graph6 from stdin,
// one line per isomorphism class) and an independent set I of q vertices, each vertex of I having at
// least D neighbours in R. Every graph on r+q vertices with kappa >= D and without a Hamiltonian path
// has this form when q = D+2 (Chvatal-Erdos: alpha >= kappa+2).
// For every such graph without a Hamiltonian path prints "NT kappa tree" ; last line gives counts.
// Optional 4th argument T: only graphs with no induced tree on T+1 vertices are generated (pruned as soon as
// a partial graph has one; the property is hereditary). With T = D+2 every NT line is a counterexample
// candidate (tree <= D+2 <= kappa+2 whenever kappa >= D).
// usage: enum12 r q D [T] < graphs_on_r_vertices.g6
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int u32;
static int n, r, q, D; static u32 adj[16], full;
static unsigned short ends[1<<16];
static long budget, tot=0, dp=0, nt=0, bad=0;
static u32 opts[256]; static int nopts; static int T=0; static long pruned=0;
static int ext(u32 mask,u32 forb,int size){
  if(size==T+1) return 1;
  u32 one=0,two=0,mm=mask;
  while(mm){int w=__builtin_ctz(mm); mm&=mm-1; two|=one&adj[w]; one|=adj[w];}
  u32 cand=one&~two&~mask&~forb;
  while(cand){u32 v=cand&-cand; cand^=v; if(ext(mask|v,forb,size+1)) return 1; forb|=v;}
  return 0;
}
static int dfs(int v,u32 vis,int cnt){
  if(cnt==n) return 1;
  if(--budget<0) return 0;
  u32 cand=adj[v]&~vis; int ord[16], key[16], c=0;
  while(cand){int w=__builtin_ctz(cand); cand&=cand-1; int kk=__builtin_popcount(adj[w]&~vis); int i=c++; while(i>0 && key[i-1]>kk){ord[i]=ord[i-1]; key[i]=key[i-1]; i--;} ord[i]=w; key[i]=kk;}
  for(int i=0;i<c;i++) if(dfs(ord[i],vis|(1u<<ord[i]),cnt+1)) return 1;
  return 0;
}
static int heur(void){
  int best=0; for(int v=1;v<n;v++) if(__builtin_popcount(adj[v])<__builtin_popcount(adj[best])) best=v;
  budget=3000; if(dfs(best,1u<<best,1)) return 1;
  for(int v=0;v<n && budget>0;v++) if(v!=best && dfs(v,1u<<v,1)) return 1;
  return 0;
}
static int traceable(void){
  for(int v=0;v<n;v++) ends[1u<<v]=1u<<v;
  for(u32 m=1;m<=full;m++){
    if((m&(m-1))==0) continue;
    u32 e=0,rr=m;
    while(rr){int v=__builtin_ctz(rr); rr&=rr-1; if(ends[m^(1u<<v)]&adj[v]) e|=1u<<v;}
    ends[m]=e;
  }
  return ends[full]!=0;
}
static int connected(u32 m){u32 seen=m&-m, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nw=adj[v]&m&~seen; seen|=nw; fr|=nw;} return seen==m;}
static void report(void){
  int t=0,k=n-1;
  for(u32 m=1;m<=full;m++){
    int c=connected(m), pc=__builtin_popcount(m);
    if(!c){ if(n-pc<k) k=n-pc; continue; }
    if(pc>t){int e=0; u32 rr=m; while(rr){int v=__builtin_ctz(rr); rr&=rr-1; e+=__builtin_popcount(adj[v]&m);} if(e/2==pc-1) t=pc;}
  }
  nt++; if(t<=k+2) bad++;
  printf("NT kappa=%d tree=%d%s  adj:",k,t,t<=k+2?"  COUNTEREXAMPLE":"");
  for(int v=0;v<n;v++) printf(" %x",adj[v]); printf("\n");
}
static void rec(int pos,int minopt){
  if(pos==q){
    tot++;
    if(heur()) return;
    dp++;
    if(traceable()) return;
    report(); return;
  }
  int v=r+pos;
  for(int o=minopt;o<nopts;o++){
    adj[v]=opts[o];
    u32 m=opts[o]; while(m){int w=__builtin_ctz(m); m&=m-1; adj[w]|=1u<<v;}
    if(T && ext(1u<<v,0,1)) pruned++; else
    rec(pos+1,o);
    m=opts[o]; while(m){int w=__builtin_ctz(m); m&=m-1; adj[w]&=~(1u<<v);}
  }
}
int main(int argc,char**argv){
  r=atoi(argv[1]); q=atoi(argv[2]); D=atoi(argv[3]); n=r+q; full=(1u<<n)-1; if(argc>4) T=atoi(argv[4]);
  for(u32 m=0;m<(1u<<r);m++) if(__builtin_popcount(m)>=D) opts[nopts++]=m;
  char line[256]; long ng=0;
  while(fgets(line,sizeof line,stdin)){
    if(line[0]-63!=r) continue;
    memset(adj,0,sizeof adj); int bit=0;
    for(int j=1;j<r;j++) for(int i=0;i<j;i++){int byte=line[1+bit/6]-63; if(byte&(32>>(bit%6))){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++;}
    if(T){int bad0=0; for(int u=0;u<r && !bad0;u++) if(ext(1u<<u,(1u<<u)-1,1)) bad0=1; if(bad0) continue;}
    ng++; rec(0,0);
  }
  printf("Rgraphs=%ld total=%ld pruned_branches=%ld exactDP=%ld nontraceable=%ld counterexamples=%ld\n",ng,tot,pruned,dp,nt,bad);
  return 0;
}
