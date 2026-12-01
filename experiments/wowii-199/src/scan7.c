// "Hereditary surplus" ss(G) = max over disjoint W, S' with G[W u S'] connected of c(G[W]) - |S'|.
// (Lemma B: ss >= 3 implies tree >= 5, ss >= 4 implies tree >= 6.)
// Input: lines "g6 n kappa tree alpha ..." (non-traceable graphs). Output: "g6 n kappa tree ss".
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int u32;
static int n; static u32 adj[16];
static unsigned char ncomp[1<<12];
static int comps(u32 m){int c=0; while(m){u32 seen=m&-m, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nw=adj[v]&m&~seen; seen|=nw; fr|=nw;} m&=~seen; c++;} return c;}
int main(int argc,char**argv){
  int mink=argc>1?atoi(argv[1]):1;
  char line[256], g6[64]; int nn,k,t,a;
  while(fgets(line,sizeof line,stdin)){
    if(sscanf(line,"%63s %d %d %d %d",g6,&nn,&k,&t,&a)!=5) continue;
    if(k<mink) continue;
    n=nn; memset(adj,0,sizeof adj); int bit=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){int byte=g6[1+bit/6]-63; if(byte&(32>>(bit%6))){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++;}
    u32 full=(1u<<n)-1; int ss=-99;
    for(u32 m=0;m<=full;m++) ncomp[m]=comps(m);
    for(u32 W=1;W<=full;W++){
      int cw=ncomp[W]; if(cw<=ss) continue;      // value <= cw
      u32 rest=full&~W;
      for(u32 S=rest;;S=(S-1)&rest){
        if(ncomp[W|S]==1){int v=cw-__builtin_popcount(S); if(v>ss) ss=v;}
        if(!S) break;
      }
    }
    printf("%s %d %d %d %d\n",g6,n,k,t,ss);
  }
  return 0;
}
