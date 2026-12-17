// Fast simulated-annealing graceful-labeling search for trees.
// Input (stdin): n, then n-1 lines "u v". Args: seconds seed
// Output: "SAT" + labeling, or "UNKNOWN" on timeout.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

static unsigned long long rngs = 88172645463325252ULL;
static inline unsigned long long xr(void){ rngs^=rngs<<13; rngs^=rngs>>7; rngs^=rngs<<17; return rngs; }
static inline double urand(void){ return (xr()>>11) * (1.0/9007199254740992.0); }

int main(int argc, char**argv){
    double budget = argc>1 ? atof(argv[1]) : 5.0;
    if(argc>2) rngs = strtoull(argv[2],0,10) * 2685821657736338717ULL + 1;
    int n; if(scanf("%d",&n)!=1) return 2;
    int m = n-1, L = n; // labels 0..n-1 for trees
    int *U = malloc(sizeof(int)*m), *V = malloc(sizeof(int)*m);
    int *deg = calloc(n,sizeof(int));
    for(int i=0;i<m;i++){ if(scanf("%d %d",&U[i],&V[i])!=2) return 2; deg[U[i]]++; deg[V[i]]++; }
    // adjacency as flat arrays
    int *adjstart = malloc(sizeof(int)*(n+1)); adjstart[0]=0;
    for(int i=0;i<n;i++) adjstart[i+1]=adjstart[i]+deg[i];
    int *adj = malloc(sizeof(int)*2*m); int *fill = calloc(n,sizeof(int));
    for(int i=0;i<m;i++){ adj[adjstart[U[i]]+fill[U[i]]++]=V[i]; adj[adjstart[V[i]]+fill[V[i]]++]=U[i]; }
    int *f = malloc(sizeof(int)*n);      // label of vertex
    int *dcnt = malloc(sizeof(int)*(L+2));
    int *dupv = malloc(sizeof(int)*n);
    struct timespec t0; clock_gettime(CLOCK_MONOTONIC,&t0);
    while(1){
        struct timespec now; clock_gettime(CLOCK_MONOTONIC,&now);
        double el = (now.tv_sec-t0.tv_sec)+(now.tv_nsec-t0.tv_nsec)*1e-9;
        if(el >= budget) break;
        for(int i=0;i<n;i++) f[i]=i;
        for(int i=n-1;i>0;i--){ int j=xr()%(i+1); int t=f[i];f[i]=f[j];f[j]=t; }
        memset(dcnt,0,sizeof(int)*(L+2));
        long cost=0;
        for(int i=0;i<m;i++){ int d=abs(f[U[i]]-f[V[i]]); if(dcnt[d]) cost++; dcnt[d]++; }
        long iters=0; const long MAXIT=4000000; long stall=0;
        while(cost>0 && iters<MAXIT){
            iters++;
            if((iters & 0xFFFF)==0){
                struct timespec nw; clock_gettime(CLOCK_MONOTONIC,&nw);
                if((nw.tv_sec-t0.tv_sec)+(nw.tv_nsec-t0.tv_nsec)*1e-9 >= budget) break;
            }
            double temp = 1.2*(1.0-(double)iters/MAXIT)+0.02;
            int a;
            if(urand()<0.9){
                // pick random duplicated-difference edge endpoint
                int tries=0; a=-1;
                while(tries++<8){ int e=xr()%m; int d=abs(f[U[e]]-f[V[e]]); if(dcnt[d]>1){ a=(xr()&1)?U[e]:V[e]; break; } }
                if(a<0) a=xr()%n;
            } else a=xr()%n;
            int b=xr()%n; if(b==a) continue;
            int la=f[a], lb=f[b];
            // collect touched edges as (vertex, neighbor) pairs; small fixed buffer
            int tx[64], tw[64], tc=0, overflow=0;
            for(int k=adjstart[a];k<adjstart[a+1];k++){ if(tc>=64){overflow=1;break;} tx[tc]=a; tw[tc]=adj[k]; tc++; }
            if(!overflow) for(int k=adjstart[b];k<adjstart[b+1];k++){ int w=adj[k]; if(w==a) continue; if(tc>=64){overflow=1;break;} tx[tc]=b; tw[tc]=w; tc++; }
            if(overflow) continue;
            int old[64]; long delta=0;
            for(int k=0;k<tc;k++){ int d=abs(f[tx[k]]-f[tw[k]]); old[k]=d; if(dcnt[d]>1) delta--; dcnt[d]--; }
            f[a]=lb; f[b]=la;
            int nd[64];
            for(int k=0;k<tc;k++){ int d=abs(f[tx[k]]-f[tw[k]]); nd[k]=d; if(dcnt[d]) delta++; dcnt[d]++; }
            if(delta<=0 || urand() < exp(-(double)delta/temp)){
                cost += delta; stall = (delta==0)? stall+1 : 0;
            } else {
                for(int k=0;k<tc;k++) dcnt[nd[k]]--;
                f[a]=la; f[b]=lb;
                for(int k=0;k<tc;k++) dcnt[old[k]]++;
                stall++;
            }
            if(stall>400000) break;
        }
        if(cost==0){
            // verify
            int ok=1; static int seen[100000]; 
            for(int i=0;i<=m;i++) seen[i]=0;
            for(int i=0;i<n;i++){ if(f[i]<0||f[i]>m||seen[f[i]]) ok=0; seen[f[i]]=1; }
            for(int i=0;i<=m;i++) seen[i]=0;
            for(int i=0;i<m;i++){ int d=abs(f[U[i]]-f[V[i]]); if(d<1||d>m||seen[d]) ok=0; seen[d]=1; }
            if(ok){ printf("SAT\n"); for(int i=0;i<n;i++) printf("%d%c",f[i], i+1<n?' ':'\n'); return 0; }
        }
    }
    printf("UNKNOWN\n");
    return 0;
}
