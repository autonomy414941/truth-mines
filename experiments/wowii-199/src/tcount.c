// independent count: number of input graphs (graph6, n<=16) whose largest induced tree has <= T vertices
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int u32;
int main(int argc,char**argv){
  int T=atoi(argv[1]); char line[256]; long tot=0, ok=0; u32 adj[16];
  while(fgets(line,sizeof line,stdin)){
    int n=line[0]-63; memset(adj,0,sizeof adj); int bit=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){int byte=line[1+bit/6]-63; if(byte&(32>>(bit%6))){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++;}
    u32 full=(1u<<n)-1; int t=0; tot++;
    for(u32 m=1;m<=full;m++){
      int pc=__builtin_popcount(m); if(pc<=t) continue;
      int e=0; u32 r=m; while(r){int v=__builtin_ctz(r); r&=r-1; e+=__builtin_popcount(adj[v]&m);} if(e!=2*(pc-1)) continue;
      u32 seen=m&-m, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nw=adj[v]&m&~seen; seen|=nw; fr|=nw;}
      if(seen==m) t=pc;
    }
    if(t<=T) ok++;
  }
  printf("graphs=%ld with_tree_le_%d=%ld\n",tot,T,ok); return 0;
}
