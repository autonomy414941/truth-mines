// Weighted blow-up test with weights in {1,2,INF}. Input: lines "g6 n kappa tree alpha" (non-traceable, n<=9).
// G^w = replace vertex v by a clique of w(v) twins. tree(G^w) = tree(G) (>= 3), kappa(G^w) = min weight of a
// vertex cut of G (for G not complete), and G^w has a Hamiltonian path iff G has a walk (no stays) in which
// every vertex v is entered between 1 and w(v) times. A weight vector with G^w non-traceable and
// tree <= kappa_w + 2 would be a counterexample. Prints VIOL lines, and counts.
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int u32;
#define INF 100
static int n; static u32 adj[16]; static int w[16];
static unsigned char ncomp[1<<10];
static int mode=3;  /* 3: weights {1,2,INF}; 2: weights {1,INF} */
static int pw3[11];
static unsigned char seen[59049*10];
static int queue[59049*10];
static int comps(u32 m){int c=0; while(m){u32 s=m&-m, fr=s; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nw=adj[v]&m&~s; s|=nw; fr|=nw;} m&=~s; c++;} return c;}
static int traceable_w(void){
  int ns=pw3[n]; memset(seen,0,(size_t)ns*n); int qh=0,qt=0;
  for(int v=0;v<n;v++){int st=pw3[v]; seen[st*n+v]=1; queue[qt++]=st*n+v;}
  while(qh<qt){
    int x=queue[qh++]; int st=x/n, cur=x%n;
    int all=1,tmp=st; for(int v=0;v<n;v++){ if(tmp%mode==0){all=0;break;} tmp/=mode; }
    if(all) return 1;
    u32 nb=adj[cur];
    while(nb){int y=__builtin_ctz(nb); nb&=nb-1; int a=(st/pw3[y])%mode; int st2;
      if(w[y]==INF){ st2 = a? st : st+pw3[y]; }
      else { if(a>=w[y]) continue; st2=st+pw3[y]; }
      if(!seen[st2*n+y]){seen[st2*n+y]=1; queue[qt++]=st2*n+y;}
    }
  }
  return 0;
}
int main(int argc,char**argv){
  char line[256], g6[64]; int nn,k,t,a; long tested=0, viol=0, tight=0, graphs=0;
  if(argc>1) mode=atoi(argv[1]);
  int maxn = mode==3 ? 9 : 10;
  pw3[0]=1; for(int i=1;i<=10;i++) pw3[i]=pw3[i-1]*mode;   /* pw3[i] = mode^i */
    while(fgets(line,sizeof line,stdin)){
    if(sscanf(line,"%63s %d %d %d %d",g6,&nn,&k,&t,&a)!=5) continue;
    n=nn; if(n>maxn) continue; memset(adj,0,sizeof adj); int bit=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){int byte=g6[1+bit/6]-63; if(byte&(32>>(bit%6))){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++;}
    u32 full=(1u<<n)-1; graphs++;
    for(u32 m=0;m<=full;m++) ncomp[m]=comps(m);
    int ncode = mode==3 ? pw3[n] : (1<<n);
    for(int code=1;code<ncode;code++){
      int c=code; for(int v=0;v<n;v++){int d=c%mode; c/=mode; w[v]= d==0?1 : (mode==3 && d==1)?2 : INF;}
      int kw=1000;
      for(u32 Z=1;Z<full;Z++){ if(ncomp[full^Z]>=2){int s=0; u32 r=Z; while(r){int v=__builtin_ctz(r); r&=r-1; s+=w[v]; if(s>=kw) break;} if(s<kw){kw=s; if(kw<t-3) break;}} }
      if(kw<t-3) continue;
      tested++;
      if(traceable_w()) continue;
      if(t<=kw+2){viol++; printf("VIOL %s n=%d t=%d code=%d kw=%d\n",g6,n,t,code,kw); fflush(stdout);}
      else tight++;
    }
  }
  printf("graphs=%ld tested_weightings=%ld violations=%ld tight(t=kw+3)=%ld\n",graphs,tested,viol,tight);
  return 0;
}
