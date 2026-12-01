// Reads graph6 (n<=16) from stdin. For each graph without a Hamiltonian path prints:
//   g6 n kappa tree alpha
// With -a also prints traceable graphs having tree <= kappa+2 and alpha >= kappa+2 (6th field T).
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int u32;
static int n; static u32 adj[16];
static unsigned short ends[1<<16];
static int traceable(void){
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
static int connected(u32 m){
  if(!m) return 0;
  u32 seen=m&-m, fr=seen;
  while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nw=adj[v]&m&~seen; seen|=nw; fr|=nw;}
  return seen==m;
}
static void invariants(int *kap,int *tree,int *alpha){
  u32 full=(1u<<n)-1; int t=0,a=0; int k=n-1;
  for(u32 m=1;m<=full;m++){
    int c=connected(m);
    int pc=__builtin_popcount(m);
    int e=0; u32 r=m; while(r){int v=__builtin_ctz(r); r&=r-1; e+=__builtin_popcount(adj[v]&m);} e/=2;
    if(c && e==pc-1 && pc>t) t=pc;
    if(e==0 && pc>a) a=pc;
    if(!c){int rem=n-pc; if(rem<k) k=rem;}
  }
  *kap=k; *tree=t; *alpha=a;
}
int main(int argc,char**argv){
  int all=(argc>1 && !strcmp(argv[1],"-a"));
  char line[256];
  while(fgets(line,sizeof line,stdin)){
    int len=strlen(line); while(len && (line[len-1]=='\n'||line[len-1]=='\r')) line[--len]=0;
    n=line[0]-63; memset(adj,0,sizeof adj);
    int bit=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){
      int byte=line[1+bit/6]-63; if(byte&(32>>(bit%6))){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++;
    }
    int tr=traceable();
    if(tr && !all) continue;
    int k,t,a; invariants(&k,&t,&a);
    if(!tr) printf("%s %d %d %d %d\n",line,n,k,t,a);
    else if(t<=k+2 && a>=k+2) printf("%s %d %d %d %d T\n",line,n,k,t,a);
  }
  return 0;
}
