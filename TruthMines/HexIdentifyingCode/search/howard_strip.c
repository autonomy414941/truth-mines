// Exact minimum density of v-periodic identifying codes (1D quotient), via
// de Bruijn window graph + Howard policy iteration for minimum mean cycle.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

static int W;
static int nm[2];
static uint64_t mk[2][64];
static uint64_t *keys; static long nkeys=0, capk=0;

static void push(uint64_t k){ if(nkeys==capk){capk=capk?capk*2:1<<20; keys=realloc(keys,capk*sizeof(uint64_t)); if(!keys){fprintf(stderr,"oom\n");exit(1);} } keys[nkeys++]=k; }

// check constraints whose max position is j in partial window bits[0..j], newest parity Pj
static inline int okat(uint64_t bits,int j,int Pj){
  int sh=(W-1)-j; // shift masks right by sh
  for(int i=0;i<nm[Pj];i++){ uint64_t m=mk[Pj][i]; if((m>>sh)<<sh != m) continue; if(((m>>sh)&bits)==0) return 0; }
  return 1;
}
static int P_final;
static void dfs(uint64_t bits,int j){ // bits filled for positions 0..j-1; now set position j
  if(j==W-1){ push(bits | ((uint64_t)P_final<<(W-1))); return; }
  int Pj = ((P_final - ((W-2)-j))%2+2)%2;
  for(int b=0;b<2;b++){ uint64_t nb=bits|((uint64_t)b<<j); if(okat(nb,j,Pj)) dfs(nb,j+1); }
}
static int cmpu(const void*a,const void*b){ uint64_t x=*(const uint64_t*)a,y=*(const uint64_t*)b; return x<y?-1:x>y; }
static long findk(uint64_t k){ long lo=0,hi=nkeys-1; while(lo<=hi){ long mid=(lo+hi)/2; if(keys[mid]==k) return mid; if(keys[mid]<k) lo=mid+1; else hi=mid-1;} return -1; }

int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); if(fscanf(f,"%d",&W)!=1) return 1;
  for(int P=0;P<2;P++){ if(fscanf(f,"%d",&nm[P])!=1) return 1; for(int i=0;i<nm[P];i++){ unsigned long long x; if(fscanf(f,"%llu",&x)!=1) return 1; mk[P][i]=x; } }
  fclose(f);
  for(P_final=0;P_final<2;P_final++) dfs(0,0);
  qsort(keys,nkeys,sizeof(uint64_t),cmpu);
  fprintf(stderr,"states %ld\n",nkeys);
  long n=nkeys;
  int32_t *succ=malloc(2*n*sizeof(int32_t));
  uint64_t lowmask=(W-1>=64)?~0ULL:((1ULL<<(W-1))-1);
  for(long v=0;v<n;v++){
    uint64_t bits=keys[v]&lowmask; int P=(keys[v]>>(W-1))&1; int Pn=1-P;
    for(int b=0;b<2;b++){
      uint64_t win=bits|((uint64_t)b<<(W-1)); int ok=1;
      for(int i=0;i<nm[Pn];i++) if((mk[Pn][i]&win)==0){ok=0;break;}
      long u=-1; if(ok){ uint64_t k2=(win>>1)|((uint64_t)Pn<<(W-1)); u=findk(k2); }
      succ[2*v+b]=(int32_t)u;
    }
  }
  // prune nodes with no successor or no predecessor
  int32_t *indeg=calloc(n,sizeof(int32_t)); char *alive=malloc(n); memset(alive,1,n);
  for(long v=0;v<n;v++) for(int b=0;b<2;b++) if(succ[2*v+b]>=0) indeg[succ[2*v+b]]++;
  // need predecessor lists for pruning by outdeg; do iterative passes instead
  int changed=1; long nal=n;
  while(changed){ changed=0;
    for(long v=0;v<n;v++) if(alive[v]){
      int od=0; for(int b=0;b<2;b++){ int32_t u=succ[2*v+b]; if(u>=0 && alive[u]) od++; }
      if(od==0 || indeg[v]==0){ alive[v]=0; nal--; changed=1; for(int b=0;b<2;b++){ int32_t u=succ[2*v+b]; if(u>=0) indeg[u]--; } }
    }
  }
  fprintf(stderr,"alive %ld\n",nal);
  // Howard
  free(indeg); free(keys);
  signed char *pb=malloc(n);
  #define pol(v) (succ[2*(v)+pb[v]])
  for(long v=0;v<n;v++) if(alive[v]){ for(int b=0;b<2;b++){ int32_t u=succ[2*v+b]; if(u>=0&&alive[u]){pb[v]=b;break;} } }
  double *lam=malloc(n*sizeof(double)), *x=malloc(n*sizeof(double));
  int32_t *mark=malloc(n*sizeof(int32_t)); int32_t *stk=malloc(n*sizeof(int32_t));
  const double eps=1e-9; int iter=0;
  while(1){
    iter++;
    for(long v=0;v<n;v++) mark[v]=0; // 0 unvisited, -1 done, >0 on stack id
    int32_t stamp=0;
    for(long s=0;s<n;s++){ if(!alive[s]||mark[s]!=0) continue;
      stamp++; long sp=0; long v=s;
      while(alive[v] && mark[v]==0){ mark[v]=stamp; stk[sp++]=v; v=pol(v); }
      if(mark[v]==stamp){ // new cycle starting at v
        long len=0; double w=0; long u=v; do{ w+=pb[u]; len++; u=pol(u); }while(u!=v);
        double L=w/len; x[v]=0; lam[v]=L; u=v;
        while(pol(u)!=v){ long nx=pol(u); x[nx]=x[u]-pb[u]+L; lam[nx]=L; mark[nx]=-1; u=nx; }
        mark[v]=-1;
      }
      // unwind stack
      while(sp>0){ long t=stk[--sp]; if(mark[t]==-1) continue; long nx=pol(t); lam[t]=lam[nx]; x[t]=pb[t]-lam[t]+x[nx]; mark[t]=-1; }
    }
    long ch=0;
    for(long v=0;v<n;v++) if(alive[v]){
      for(int b=0;b<2;b++){ int32_t u=succ[2*v+b]; if(u<0||!alive[u]||b==pb[v]) continue;
        if(lam[u]<lam[v]-eps){ pb[v]=b; ch++; }
        else if(fabs(lam[u]-lam[v])<eps && b-lam[v]+x[u] < x[v]-eps){ pb[v]=b; ch++; }
      }
    }
    double mn=1e9; for(long v=0;v<n;v++) if(alive[v]&&lam[v]<mn) mn=lam[v];
    fprintf(stderr,"iter %d changes %ld min %.9f\n",iter,ch,mn);
    if(ch==0) break;
  }
  double mn=1e9; long arg=-1; for(long v=0;v<n;v++) if(alive[v]&&lam[v]<mn){mn=lam[v];arg=v;}
  // extract cycle
  long v=arg; for(long i=0;i<n && i<10000000;i++) v=pol(v);
  long u=v; long len=0, w=0; printf("cycle_bits ");
  do{ printf("%d",pb[u]); w+=pb[u]; len++; u=pol(u); }while(u!=v);
  printf("\nmin %.12f cycle %ld/%ld\n",mn,w,len);
  return 0;
}
