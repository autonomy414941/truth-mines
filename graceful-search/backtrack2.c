// Exact backtracking graceful-labeling solver for trees.
// Processes edge differences m, m-1, ..., 1; at each unclaimed difference
// branches over all feasible (edge, label-pair) placements. Newly completed
// edges claim their (smaller) differences immediately. Complete: UNSAT
// means no graceful labeling exists.
// Input (stdin): n, then n-1 lines "u v". Args: seconds [nodelimit]
// Output: "SAT" + labeling / "UNSAT nodes" / "UNKNOWN nodes".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int n, m;
static int *U, *V;
static int *adjstart, *adj, *adje; // adjacency with edge ids
static int *lab;        // -1 unassigned else label
static char *usedLab, *diffUsed, *edgeDone;
static long nodes = 0, nodelimit = 0;
static double deadline;
static int timedout = 0;
static int count_mode = 0;
static long labelcap = 0, labelcount = 0;
static int *edgeperm = NULL; // iteration order over edges (identity if NULL)
static unsigned long long rngs = 88172645463325252ULL;
static inline unsigned long long xr(void){ rngs^=rngs<<13; rngs^=rngs>>7; rngs^=rngs<<17; return rngs; }

static double now_s(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec + t.tv_nsec*1e-9; }

// claim all newly completed edges incident to vertices whose label changed.
// changed[] lists vertices assigned in this move. Returns 0 on conflict.
// On success, fills claimed[] with edge ids newly marked done (for undo),
// and *nclaimed.
static int claim_completed(const int* changed, int nch, int* claimed, int* nclaimed){
    *nclaimed = 0;
    for(int ci=0; ci<nch; ci++){
        int v = changed[ci];
        for(int k=adjstart[v]; k<adjstart[v+1]; k++){
            int e = adje[k], w = adj[k];
            if(edgeDone[e] || lab[w] < 0) continue;
            int d = abs(lab[v]-lab[w]);
            if(d==0 || diffUsed[d]) return 0;
            diffUsed[d]=1; edgeDone[e]=1;
            claimed[(*nclaimed)++]=e;
        }
    }
    return 1;
}

static void undo_claims(const int* claimed, int nclaimed){
    for(int i=0;i<nclaimed;i++){ int e=claimed[i]; edgeDone[e]=0; diffUsed[abs(lab[U[e]]-lab[V[e]])]=0; }
}

static int solve_from(int d){
    if(d==0){
        if(count_mode){ labelcount++; return labelcount >= labelcap; }
        return 1;
    }
    if(diffUsed[d]) return solve_from(d-1);
    if((++nodes & 0x3FF)==0){
        if(nodelimit && nodes>nodelimit){ timedout=1; return 0; }
        if(now_s()>deadline){ timedout=1; return 0; }
    }
    // candidate placements: (edge, lu, lv) meaning lab[U]=lu, lab[V]=lv
    // prefer edges with an already labeled endpoint: two passes.
    for(int pass=0; pass<2; pass++){
        for(int ei=0; ei<m; ei++){
            int e = edgeperm ? edgeperm[ei] : ei;
            if(edgeDone[e]) continue;
            int u=U[e], v=V[e], lu=lab[u], lv=lab[v];
            int nlabeled = (lu>=0) + (lv>=0);
            if(pass==0 && nlabeled!=1) continue;
            if(pass==1 && nlabeled!=0) continue;
            if(nlabeled==2) continue; // cannot happen (would be done)
            // generate options (a,b): lab[u]=a, lab[v]=b, |a-b|=d
            int opts[2][2]; int nopts=0;
            if(nlabeled==1){
                if(lu>=0){ if(lu+d<=m && !usedLab[lu+d]){ opts[nopts][0]=lu; opts[nopts][1]=lu+d; nopts++; }
                           if(lu-d>=0 && !usedLab[lu-d]){ opts[nopts][0]=lu; opts[nopts][1]=lu-d; nopts++; } }
                else     { if(lv+d<=m && !usedLab[lv+d]){ opts[nopts][0]=lv+d; opts[nopts][1]=lv; nopts++; }
                           if(lv-d>=0 && !usedLab[lv-d]){ opts[nopts][0]=lv-d; opts[nopts][1]=lv; nopts++; } }
                for(int oi=0; oi<nopts; oi++){
                    int a=opts[oi][0], b=opts[oi][1];
                    int changed[2], nch=0;
                    if(lu<0){ lab[u]=a; usedLab[a]=1; changed[nch++]=u; }
                    if(lv<0){ lab[v]=b; usedLab[b]=1; changed[nch++]=v; }
                    diffUsed[d]=1; edgeDone[e]=1;
                    int claimed[8192]; int ncl=0;
                    int ok = claim_completed(changed, nch, claimed, &ncl);
                    if(ok && solve_from(d-1)) return 1;
                    undo_claims(claimed, ncl);
                    diffUsed[d]=0; edgeDone[e]=0;
                    if(lu<0){ lab[u]=-1; usedLab[a]=0; }
                    if(lv<0){ lab[v]=-1; usedLab[b]=0; }
                    if(timedout) return 0;
                }
            } else {
                // both unlabeled: branch over x with x, x+d free; orientations
                for(int x=0; x+d<=m; x++){
                    if(usedLab[x] || usedLab[x+d]) continue;
                    for(int ori=0; ori<2; ori++){
                        int a = ori? x+d : x, b = ori? x : x+d;
                        lab[u]=a; lab[v]=b; usedLab[a]=1; usedLab[b]=1;
                        diffUsed[d]=1; edgeDone[e]=1;
                        int changed[2]={u,v};
                        int claimed[8192]; int ncl=0;
                        int ok = claim_completed(changed, 2, claimed, &ncl);
                        if(ok && solve_from(d-1)) return 1;
                        undo_claims(claimed, ncl);
                        diffUsed[d]=0; edgeDone[e]=0;
                        lab[u]=-1; lab[v]=-1; usedLab[a]=0; usedLab[b]=0;
                        if(timedout) return 0;
                        if(d==m) break; // complement symmetry: at d=m, x=0 only, one orientation
                    }
                    if(d==m) break; // only x=0 possible anyway (x+m<=m), keep guard
                }
            }
        }
    }
    return 0;
}

static void reset_state(void){
    for(int i=0;i<n;i++) lab[i]=-1;
    memset(usedLab,0,m+1); memset(diffUsed,0,m+1); memset(edgeDone,0,m);
    timedout=0;
}

int main(int argc, char**argv){
    double budget = argc>1 ? atof(argv[1]) : 30.0;
    if(argc>2) nodelimit = atol(argv[2]);
    long seed = argc>3 ? atol(argv[3]) : 0; // >0: randomized-restart mode (SAT-finding)
    if(argc>4){ labelcap = atol(argv[4]); if(labelcap>0){ count_mode=1; } }
    if(scanf("%d",&n)!=1) return 2;
    m=n-1;
    U=malloc(sizeof(int)*m); V=malloc(sizeof(int)*m);
    int *deg=calloc(n,sizeof(int));
    for(int i=0;i<m;i++){ if(scanf("%d %d",&U[i],&V[i])!=2) return 2; deg[U[i]]++; deg[V[i]]++; }
    adjstart=malloc(sizeof(int)*(n+1)); adjstart[0]=0;
    for(int i=0;i<n;i++) adjstart[i+1]=adjstart[i]+deg[i];
    adj=malloc(sizeof(int)*2*m); adje=malloc(sizeof(int)*2*m);
    int *fill=calloc(n,sizeof(int));
    for(int i=0;i<m;i++){ int p=adjstart[U[i]]+fill[U[i]]++; adj[p]=V[i]; adje[p]=i;
                          p=adjstart[V[i]]+fill[V[i]]++; adj[p]=U[i]; adje[p]=i; }
    lab=malloc(sizeof(int)*n); for(int i=0;i<n;i++) lab[i]=-1;
    usedLab=calloc(m+1,1); diffUsed=calloc(m+1,1); edgeDone=calloc(m,1);
    deadline = now_s()+budget;
    int res = 0, exhausted = 0;
    if(count_mode && seed>0){
        rngs = (unsigned long long)seed * 2685821657736338717ULL + 1;
        edgeperm = malloc(sizeof(int)*m);
        for(int i=0;i<m;i++) edgeperm[i]=i;
        for(int i=m-1;i>0;i--){ int j=xr()%(i+1); int t=edgeperm[i]; edgeperm[i]=edgeperm[j]; edgeperm[j]=t; }
        res = solve_from(m);
    } else if(seed>0){
        rngs = (unsigned long long)seed * 2685821657736338717ULL + 1;
        edgeperm = malloc(sizeof(int)*m);
        long cap = 20000;
        while(now_s() < deadline){
            for(int i=0;i<m;i++) edgeperm[i]=i;
            for(int i=m-1;i>0;i--){ int j=xr()%(i+1); int t=edgeperm[i]; edgeperm[i]=edgeperm[j]; edgeperm[j]=t; }
            reset_state();
            nodelimit = nodes + cap;
            res = solve_from(m);
            if(res) break;
            if(!timedout){ exhausted = 1; break; } // full exhaustion under cap: genuine UNSAT
            cap = cap*2; if(cap > 50000000) cap = 50000000;
        }
        if(!res && !exhausted) timedout = 1;
        if(exhausted) timedout = 0;
    } else {
        res = solve_from(m);
    }
    if(count_mode){
        int capped = (labelcount >= labelcap);
        printf("COUNT %ld %s nodes %ld\n", labelcount,
               capped ? "capped" : (timedout ? "partial" : "exact"), nodes);
        return 0;
    }
    if(res){
        // verify
        int ok=1; char *seen=calloc(m+1,1);
        for(int i=0;i<n;i++){ if(lab[i]<0||lab[i]>m||seen[lab[i]]) ok=0; seen[lab[i]]=1; }
        memset(seen,0,m+1);
        for(int i=0;i<m;i++){ int d=abs(lab[U[i]]-lab[V[i]]); if(d<1||d>m||seen[d]) ok=0; seen[d]=1; }
        if(!ok){ printf("ERROR solver produced invalid labeling\n"); return 3; }
        printf("SAT\n"); for(int i=0;i<n;i++) printf("%d%c",lab[i], i+1<n?' ':'\n');
        printf("nodes %ld\n", nodes);
    } else if(timedout){ printf("UNKNOWN nodes %ld\n", nodes); }
    else { printf("UNSAT nodes %ld\n", nodes); }
    return 0;
}
