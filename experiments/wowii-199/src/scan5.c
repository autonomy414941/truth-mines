// usage: scan5 K < graph6     (n <= 16)
// Prints every input graph that has vertex connectivity >= K and no Hamiltonian path, as
//   "NT g6 n".  Last line: counts. Used on the output of geng_t{K+3} (graphs with tree <= K+2),
// so every NT line would be a counterexample to WOWII 199 (tree <= K+2 <= kappa+2).
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int u32;
static int n, K; static u32 adj[16], full;
static unsigned short ends[1<<16];
static long budget;
static int connected(u32 m){
  u32 seen=m&-m, fr=seen;
  while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nw=adj[v]&m&~seen; seen|=nw; fr|=nw;}
  return seen==m;
}
static int kconn(void){           // true iff no set of fewer than K vertices disconnects
  if(n<=K) return 0;
  if(!connected(full)) return 0;
  if(K>=2) for(int a=0;a<n;a++) if(!connected(full&~(1u<<a))) return 0;
  if(K>=3) for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(!connected(full&~(1u<<a)&~(1u<<b))) return 0;
  if(K>=4) for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) for(int c=b+1;c<n;c++) if(!connected(full&~(1u<<a)&~(1u<<b)&~(1u<<c))) return 0;
  return 1;
}
static int dfs(int v,u32 vis,int cnt){
  if(cnt==n) return 1;
  if(--budget<0) return 0;
  u32 cand=adj[v]&~vis; int ord[16], key[16], c=0;
  while(cand){int w=__builtin_ctz(cand); cand&=cand-1; int kk=__builtin_popcount(adj[w]&~vis); int i=c++; while(i>0 && key[i-1]>kk){ord[i]=ord[i-1]; key[i]=key[i-1]; i--;} ord[i]=w; key[i]=kk;}
  for(int i=0;i<c;i++) if(dfs(ord[i],vis|(1u<<ord[i]),cnt+1)) return 1;
  return 0;
}
static int heur(void){            // 1 = Hamiltonian path found, 0 = unknown
  int best=0; for(int v=1;v<n;v++) if(__builtin_popcount(adj[v])<__builtin_popcount(adj[best])) best=v;
  budget=3000; if(dfs(best,1u<<best,1)) return 1;
  for(int v=0;v<n && budget>0;v++) if(v!=best && dfs(v,1u<<v,1)) return 1;
  return 0;
}
static int traceable(void){
  for(int v=0;v<n;v++) ends[1u<<v]=1u<<v;
  for(u32 m=1;m<=full;m++){
    if((m&(m-1))==0) continue;
    u32 e=0,r=m;
    while(r){int v=__builtin_ctz(r); r&=r-1; if(ends[m^(1u<<v)]&adj[v]) e|=1u<<v;}
    ends[m]=e;
  }
  return ends[full]!=0;
}
int main(int argc,char**argv){
  K=atoi(argv[1]); char line[256]; long tot=0, kc=0, dp=0, nt=0;
  while(fgets(line,sizeof line,stdin)){
    int len=strlen(line); while(len && (line[len-1]=='\n'||line[len-1]=='\r')) line[--len]=0;
    if(!len) continue;
    n=line[0]-63; memset(adj,0,sizeof adj); full=(1u<<n)-1;
    int bit=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){int byte=line[1+bit/6]-63; if(byte&(32>>(bit%6))){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++;}
    tot++;
    if(!kconn()) continue;
    kc++;
    if(heur()) continue;
    dp++;
    if(traceable()) continue;
    nt++; printf("NT %s %d\n",line,n); fflush(stdout);
  }
  printf("total=%ld kconnected=%ld exactDP=%ld nontraceable=%ld\n",tot,kc,dp,nt);
  return 0;
}
