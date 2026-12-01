// Input: lines "NT g6 n" (from scan5) or plain graph6, n <= 12. For each graph prints
//   g6 n kappa tree sc ss
// sc = max_S c(G-S)-|S| (S nonempty proper), ss = max over disjoint W,S' with G[W u S'] connected of c(G[W])-|S'|.
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int u32;
static int n; static u32 adj[16];
static unsigned char ncomp[1<<12];
static int comps(u32 m){int c=0; while(m){u32 seen=m&-m, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nw=adj[v]&m&~seen; seen|=nw; fr|=nw;} m&=~seen; c++;} return c;}
int main(void){
  char line[256], a[64], b[64];
  while(fgets(line,sizeof line,stdin)){
    int f=sscanf(line,"%63s %63s",a,b); if(f<1) continue;
    char *g6=a; if(!strcmp(a,"NT")){ if(f<2) continue; g6=b; } else if(!strncmp(a,"total=",6)) continue;
    n=g6[0]-63; memset(adj,0,sizeof adj); int bit=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){int byte=g6[1+bit/6]-63; if(byte&(32>>(bit%6))){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++;}
    u32 full=(1u<<n)-1; int t=0,k=n-1,sc=-99,ss=-99;
    ncomp[0]=0;
    for(u32 m=1;m<=full;m++){
      int c=comps(m); ncomp[m]=c; int pc=__builtin_popcount(m);
      if(c==1 && pc>t){int e=0; u32 r=m; while(r){int v=__builtin_ctz(r); r&=r-1; e+=__builtin_popcount(adj[v]&m);} if(e/2==pc-1) t=pc;}
      if(c>1 && n-pc<k) k=n-pc;
      if(m!=full && c-(n-pc)>sc) sc=c-(n-pc);
    }
    for(u32 W=1;W<=full;W++){
      int cw=ncomp[W]; if(cw<=ss) continue;
      u32 rest=full&~W;
      for(u32 S=rest;;S=(S-1)&rest){
        if(ncomp[W|S]==1){int v=cw-__builtin_popcount(S); if(v>ss) ss=v;}
        if(!S) break;
      }
    }
    printf("%s %d %d %d %d %d\n",g6,n,k,t,sc,ss);
  }
  return 0;
}
