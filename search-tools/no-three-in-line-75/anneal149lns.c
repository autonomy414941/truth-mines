// No-three-in-line permutation-pair annealer.
// State: permutations p,q of 0..n-1, p[i]!=q[i]; points (i,p[i]), (i,q[i]).
// Cost: number of collinear triples. Incremental line point-counts in a hash table.
// Usage: anneal n seed seconds [initfile] [outfile]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>

static int n, N;
static int *P[2];            // P[0]=p, P[1]=q : P[t][i] = column
static int *px, *py;         // point coords, index = t*n+i
static long ptriple[4096];   // triples through each point
static int jdir[4096];       // direction slot per point index during gather

// primitive direction tables for dx,dy in [-127,127]
static int primx[255][255], primy[255][255];
static int gcd_(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }

// hash table: key -> count (points on line)
#define HSIZE (1<<17)
#define HMASK (HSIZE-1)
static uint32_t hkey[HSIZE];
static uint8_t hcnt[HSIZE];
static uint8_t hused[HSIZE];
static long hinsertions;

static inline uint32_t linekey(int ax,int ay,int bx,int by){
    int dx=bx-ax, dy=by-ay;
    int ux=primx[dx+127][dy+127], uy=primy[dx+127][dy+127];
    int a=uy, b=-ux;
    int c=a*ax+b*ay;
    return (uint32_t)((a+128)<<24)|((b+128)<<16)|(uint32_t)(c+16384);
}
static inline int hfind(uint32_t k){
    uint32_t h=(k*2654435761u)&HMASK;
    long probes=0;
    while(hused[h] && hkey[h]!=k){ h=(h+1)&HMASK; if(++probes>2000000){ fprintf(stderr,"HFIND PROBE OVERFLOW ins=%ld\n",hinsertions); exit(5);} }
    return (int)h;
}
static long cost; // total triples
static inline long C2(long x){ return x*(x-1)/2; }

// dedupe marks for directions through a point: index (a+127)*255+(b+127)
static int seen[255*255];
static int seen_token=1;

// Per-direction multiplicity scratch (number of other points on each line through (x,y)).
static int dcount[255*255];
static int dlist[512];
// Gather distinct directions from (x,y) to all points except idx; returns count of distinct dirs.
static int gather_dirs(int idx,int x,int y){
    seen_token++;
    int nd=0;
    for(int j=0;j<N;j++){
        if(j==idx || px[j]<0) continue;
        int dx=px[j]-x, dy=py[j]-y;
        int ux=primx[dx+127][dy+127], uy=primy[dx+127][dy+127];
        int a=uy, b=-ux;
        int sidx=(a+127)*255+(b+127);
        if(seen[sidx]!=seen_token){ seen[sidx]=seen_token; dcount[sidx]=0; dlist[nd++]=sidx; }
        dcount[sidx]++; jdir[j]=sidx;
    }
    return nd;
}
// Remove point idx at (x,y): for each line through it with m other points, destroy C(m,2) triples.
static void remove_point(int idx,int x,int y){
    int nd=gather_dirs(idx,x,y);
    for(int j=0;j<N;j++){ if(j==idx||px[j]<0) continue; ptriple[j]-=(dcount[jdir[j]]-1); }
    for(int t=0;t<nd;t++){
        int sidx=dlist[t]; int m=dcount[sidx];
        int a=sidx/255-127, b=sidx%255-127;
        int c=a*x+b*y;
        uint32_t k=(uint32_t)((a+128)<<24)|((b+128)<<16)|(uint32_t)(c+16384);
        int h=hfind(k);
        if(!hused[h]){ hused[h]=1; hkey[h]=k; hinsertions++; }
        cost-=C2(m); ptriple[idx]-=C2(m);
        hcnt[h]=(uint8_t)m;
    }
}
// Add point idx at (x,y): for each line through it with m other (already present) points, create C(m,2) triples.
static void add_point(int idx,int x,int y){
    int nd=gather_dirs(idx,x,y);
    for(int j=0;j<N;j++){ if(j==idx||px[j]<0) continue; ptriple[j]+=(dcount[jdir[j]]-1); }
    for(int t=0;t<nd;t++){
        int sidx=dlist[t]; int m=dcount[sidx];
        int a=sidx/255-127, b=sidx%255-127;
        int c=a*x+b*y;
        uint32_t k=(uint32_t)((a+128)<<24)|((b+128)<<16)|(uint32_t)(c+16384);
        int h=hfind(k);
        if(!hused[h]){ hused[h]=1; hkey[h]=k; hinsertions++; }
        cost+=C2(m); ptriple[idx]+=C2(m);
        hcnt[h]=(uint8_t)(m+1);
    }
}
static long ecost_now(){
    long mx=0; for(int i=0;i<N;i++) if(ptriple[i]>mx) mx=ptriple[i];
    return cost-mx;
}

static uint64_t rngs;
static inline uint64_t rnd64(){ rngs^=rngs<<13; rngs^=rngs>>7; rngs^=rngs<<17; return rngs; }
static inline int rndint(int m){ return (int)(rnd64()%(uint64_t)m); }
static inline double rndd(){ return (rnd64()>>11)*(1.0/9007199254740992.0); }

static void build_cost(){
    memset(hused,0,sizeof(hused)); memset(hcnt,0,sizeof(hcnt)); cost=0; hinsertions=0;
    for(int i=0;i<N;i++){ px[i]=i%n; py[i]=P[i/n][i%n]; }
    // insert points one by one: temporarily set all points present for line computation.
    // add_point loops over all j!=idx using current px,py: to build correctly,
    // we instead count lines per point over j>idx using pair deduplication by direction.
    // Simpler: zero cost, then for each i, add_point with only later points "active":
    // we emulate by first moving all points far away? Instead do direct pair counting:
    // (fallback simple O(N^3) build used once at start / restart)
    // Direct: for each i, dedupe directions to j>i, increment line count of "points seen so far through i".
    // We do full recompute of cnt: for each pair (i<j) is not enough. Use this:
    //   for i in 0..N-1: for each distinct line through i (dedupe over all j), cnt[line]++
    // then cost=sum C(cnt,3). Each point increments its lines once. Correct.
    for(int i=0;i<N;i++) ptriple[i]=0;
    for(int i=0;i<N;i++){
        int nd=gather_dirs(i,px[i],py[i]);
        for(int t=0;t<nd;t++){
            int sidx=dlist[t]; int m=dcount[sidx];
            int a=sidx/255-127, b=sidx%255-127;
            int c=a*px[i]+b*py[i];
            uint32_t k=(uint32_t)((a+128)<<24)|((b+128)<<16)|(uint32_t)(c+16384);
            int h=hfind(k);
            if(!hused[h]){ hused[h]=1; hkey[h]=k; hinsertions++; }
            hcnt[h]++;
            ptriple[i]+=C2(m);
        }
    }
    cost=0;
    for(int h=0;h<HSIZE;h++) if(hused[h] && hcnt[h]>=3) cost+=(long)hcnt[h]*(hcnt[h]-1)*(hcnt[h]-2)/6;
}

static void random_perm(int *a){
    for(int i=0;i<n;i++) a[i]=i;
    for(int i=n-1;i>0;i--){ int j=rndint(i+1); int t=a[i];a[i]=a[j];a[j]=t; }
}
static void init_random(){
    random_perm(P[0]); random_perm(P[1]);
    for(int i=0;i<n;i++) if(P[0][i]==P[1][i]){
        int j=(i+1)%n; int t=P[1][i];P[1][i]=P[1][j];P[1][j]=t;
    }
    for(int i=0;i<n;i++) if(P[0][i]==P[1][i]){ // rare, fix by rotate
        int t=P[1][0]; for(int k=0;k<n-1;k++) P[1][k]=P[1][k+1]; P[1][n-1]=t;
    }
}

static void save_state(FILE*f){
    fprintf(f,"%d\n",n);
    for(int t=0;t<2;t++){ for(int i=0;i<n;i++) fprintf(f,"%d ",P[t][i]); fprintf(f,"\n"); }
}
static int load_state(const char*path){
    FILE*f=fopen(path,"r"); if(!f) return 0;
    int nn; if(fscanf(f,"%d",&nn)!=1||nn!=n){ fclose(f); return 0; }
    for(int t=0;t<2;t++) for(int i=0;i<n;i++) if(fscanf(f,"%d",&P[t][i])!=1){ fclose(f); return 0; }
    fclose(f); return 1;
}


static void apply_swap(int t,int i,int j){
    int ci=P[t][i], cj=P[t][j];
    int ia=t*n+i, ib=t*n+j;
    int oax=px[ia],oay=py[ia],obx=px[ib],oby=py[ib];
    px[ia]=-1000; remove_point(ia,oax,oay);
    px[ib]=-1000; remove_point(ib,obx,oby);
    px[ib]=j; py[ib]=ci; add_point(ib,j,ci);
    px[ia]=i; py[ia]=cj; add_point(ia,i,cj);
    P[t][i]=cj; P[t][j]=ci;
}
// Ruin K rows (biased to bad rows) and greedily refill minimizing added triples.
static int badpts_g[1024]; static int nbad_g;
static void lns_ruin_recreate(int K){
    int rows[512]; int inrows[512]={0}; int nr=0;
    // seed rows from bad points
    for(int s=0;s<64 && nr<K;s++){
        if(nbad_g==0) break;
        int r=badpts_g[rndint(nbad_g)]%n;
        if(!inrows[r]){ inrows[r]=1; rows[nr++]=r; }
    }
    while(nr<K){ int r=rndint(n); if(!inrows[r]){ inrows[r]=1; rows[nr++]=r; } }
    int Cp[512], Cq[512];
    for(int i=0;i<nr;i++){ Cp[i]=P[0][rows[i]]; Cq[i]=P[1][rows[i]]; }
    // ruin: remove all points in these rows
    for(int i=0;i<nr;i++) for(int t=0;t<2;t++){
        int idx=t*n+rows[i]; int ox=px[idx], oy=py[idx];
        px[idx]=-1000; remove_point(idx,ox,oy);
    }
    int usedp[512]={0}, usedq[512]={0};
    // refill rows in random order
    int ord[512]; for(int i=0;i<nr;i++) ord[i]=i;
    for(int i=nr-1;i>0;i--){ int j=rndint(i+1); int t=ord[i];ord[i]=ord[j];ord[j]=t; }
    for(int oi=0;oi<nr;oi++){
        int r=rows[ord[oi]];
        // choose p-column u minimizing cost after placing (r,u)
        int bestu=-1; long bestc=1L<<60;
        int remq=0, soleq=-1;
        for(int s=0;s<nr;s++) if(!usedq[s]){ remq++; soleq=Cq[s]; }
        for(int s=0;s<nr;s++){
            if(usedp[s]) continue;
            int u=Cp[s]; if(remq==1 && u==soleq) continue;
            int idx=r;
            px[idx]=r; py[idx]=u; add_point(idx,r,u);
            long c=cost;
            px[idx]=-1000; remove_point(idx,r,u);
            if(c<bestc || (c==bestc && rndd()<0.3)){ bestc=c; bestu=s; }
        }
        int u=Cp[bestu]; usedp[bestu]=1;
        { int idx=r; px[idx]=r; py[idx]=u; add_point(idx,r,u); P[0][r]=u; }
        // choose q-column v != u
        int bestv=-1; bestc=1L<<60;
        for(int s=0;s<nr;s++){
            if(usedq[s]) continue;
            int v=Cq[s]; if(v==u) continue;
            int idx=n+r;
            px[idx]=r; py[idx]=v; add_point(idx,r,v);
            long c=cost;
            px[idx]=-1000; remove_point(idx,r,v);
            if(c<bestc || (c==bestc && rndd()<0.3)){ bestc=c; bestv=s; }
        }
        if(bestv<0){ // only u left in Cq (can happen if u equals sole remaining q-col): swap u choice fallback
            // find any unused q col (must exist), if it equals u, we have a problem: swap u with another row's p later; use it anyway via direct place bypassing validity is impossible.
            // Fallback: pick unused q col w; if w==u, exchange this row's u with a previously placed row is complex; instead choose second-best u path: simple retry handled by caller via cost (should be rare).
            for(int s=0;s<nr;s++) if(!usedq[s]){ bestv=s; break; }
        }
        int v=Cq[bestv]; usedq[bestv]=1;
        { int idx=n+r; px[idx]=r; py[idx]=v; add_point(idx,r,v); P[1][r]=v; }
    }
}
static int swap_valid(int t,int i,int j){
    return P[t][j]!=P[1-t][i] && P[t][i]!=P[1-t][j];
}
int main(int argc,char**argv){
    if(argc<4){ fprintf(stderr,"usage: anneal n seed seconds [initfile] [outfile]\n"); return 1; }
    n=atoi(argv[1]); uint64_t seed=strtoull(argv[2],0,10); double seconds=atof(argv[3]);
    const char* initfile = argc>4?argv[4]:0;
    const char* outfile = argc>5?argv[5]:0;
    N=2*n;
    rngs=seed?seed:88172645463325252ULL; for(int i=0;i<10;i++) rnd64();
    for(int dx=-127;dx<=127;dx++) for(int dy=-127;dy<=127;dy++){
        if(dx==0&&dy==0){ primx[127][127]=0; primy[127][127]=0; continue; }
        int g=gcd_(abs(dx),abs(dy)); int ux=dx/g, uy=dy/g;
        if(ux<0||(ux==0&&uy<0)){ ux=-ux; uy=-uy; }
        primx[dx+127][dy+127]=ux; primy[dx+127][dy+127]=uy;
    }
    P[0]=malloc(n*sizeof(int)); P[1]=malloc(n*sizeof(int));
    px=malloc(N*sizeof(int)); py=malloc(N*sizeof(int));
    int loaded=0;
    if(initfile && strcmp(initfile,"-")!=0) loaded=load_state(initfile);
    if(!loaded) init_random();
    build_cost();
    fprintf(stderr,"start cost=%ld ecost=%ld\n",cost,ecost_now());
    long best=ecost_now();
    int *bP0=malloc(n*sizeof(int)), *bP1=malloc(n*sizeof(int));
    memcpy(bP0,P[0],n*sizeof(int)); memcpy(bP1,P[1],n*sizeof(int));
    struct timespec t0; clock_gettime(CLOCK_MONOTONIC,&t0);
    double T=2.0, Tend=0.02;
    long iter=0, since_best=0, last_rebuild=0;
    // bad-point cache
    int *badpts=malloc(N*sizeof(int)); int nbad=0; long bad_refresh=0;
    while(1){
        iter++;
        if(hinsertions>60000){ long oc=cost; build_cost(); if(cost!=oc){ fprintf(stderr,"REBUILD COST CHANGE %ld -> %ld\n",oc,cost); } }
        if((iter&0xFFF)==0){
            struct timespec now; clock_gettime(CLOCK_MONOTONIC,&now);
            double el=(now.tv_sec-t0.tv_sec)+(now.tv_nsec-t0.tv_nsec)*1e-9;
            if(el>seconds) break;
            double frac=el/seconds; if(frac>1) frac=1;
            T=0.9*pow(0.08/0.9, frac);
            (void)0;
            if(cost<best){ /* handled below */ }
        }
        // refresh bad points occasionally
        if(iter-bad_refresh>4000){
            bad_refresh=iter; nbad=0;
            // point participates in a bad triple if some line through it has cnt>=3 and another point on it
            // recompute via pairs: for i<j, line cnt>=3 => both bad
            static uint8_t isbad[100000];
            memset(isbad,0,N);
            for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){
                uint32_t k=linekey(px[i],py[i],px[j],py[j]);
                int h=hfind(k);
                if(hused[h]&&hcnt[h]>=3){ isbad[i]=1; isbad[j]=1; }
            }
            for(int i=0;i<N;i++) if(isbad[i]) badpts[nbad++]=i;
            nbad_g=nbad; for(int i=0;i<nbad && i<1024;i++) badpts_g[i]=badpts[i];
        }
        // move: greedy best-partner swap for a bad point, or random swap
        long oldcost=ecost_now();
        int applied=0;
        double mv=rndd();
        if(nbad>0 && mv<0.12){
            int bp=badpts[rndint(nbad)];
            int t=bp/n, i=bp%n;
            int bestj=-1; long bestd=1L<<60;
            int cand[20]; int ncand=0;
            for(int s=0;s<10;s++){ int q=badpts[rndint(nbad)]; if(q/n==t && q%n!=i) cand[ncand++]=q%n; }
            for(int s=0;s<10;s++){ int j=rndint(n); if(j!=i) cand[ncand++]=j; }
            for(int s=0;s<ncand;s++){
                int j=cand[s];
                if(!swap_valid(t,i,j)) continue;
                apply_swap(t,i,j);
                long d=ecost_now()-oldcost;
                apply_swap(t,i,j); // revert
                if(d<bestd || (d==bestd && rndd()<0.3)){ bestd=d; bestj=j; }
            }
            if(bestj>=0){
                if(bestd<=0 || rndd()<exp(-bestd/T)){ apply_swap(t,i,bestj); applied=1; }
            }
        } else if(mv<0.22){
            int t=rndint(2);
            int i=rndint(n), j=rndint(n), k=rndint(n);
            if(i!=j && j!=k && i!=k){
                int a=P[t][i], b=P[t][j], c=P[t][k];
                // rotation (i,j,k) -> values (c,a,b): valid if no clash with other perm
                if(c!=P[1-t][i] && a!=P[1-t][j] && b!=P[1-t][k]){
                    apply_swap(t,i,j); apply_swap(t,i,k);
                    long d=ecost_now()-oldcost;
                    if(d<=0 || rndd()<exp(-d/T)){ applied=1; }
                    else { apply_swap(t,i,k); apply_swap(t,i,j); }
                }
            }
        } else {
            int t,i,j;
            if(nbad>0 && rndd()<0.75){
                int bp=badpts[rndint(nbad)]; t=bp/n; i=bp%n; j=rndint(n); if(j==i) j=(j+1)%n;
            } else { t=rndint(2); i=rndint(n); j=rndint(n); if(i==j) continue; }
            if(!swap_valid(t,i,j)) continue;
            apply_swap(t,i,j);
            long d=ecost_now()-oldcost;
            if(d<=0 || rndd()<exp(-d/T)){ applied=1; } else { apply_swap(t,i,j); }
        }
        if(applied && ecost_now()<best){
            best=ecost_now(); since_best=0;
            memcpy(bP0,P[0],n*sizeof(int)); memcpy(bP1,P[1],n*sizeof(int));
            fprintf(stderr,"iter %ld best %ld T %.3f\n",iter,best,T);
            if(outfile){ FILE*f=fopen(outfile,"w"); if(f){ int *s0=P[0],*s1=P[1]; P[0]=bP0; P[1]=bP1; save_state(f); P[0]=s0; P[1]=s1; fclose(f);} }
            if(best==0) break;
        } else since_best++;
        if(since_best>250000){ // LNS from best
            memcpy(P[0],bP0,n*sizeof(int)); memcpy(P[1],bP1,n*sizeof(int));
            build_cost();
            int K=8+rndint(18);
            lns_ruin_recreate(K);
            since_best=0; bad_refresh=0;
            if(ecost_now()<best){
                best=ecost_now();
                memcpy(bP0,P[0],n*sizeof(int)); memcpy(bP1,P[1],n*sizeof(int));
                fprintf(stderr,"iter %ld best %ld (lns K=%d)\n",iter,best,K);
                if(outfile){ FILE*f=fopen(outfile,"w"); if(f){ int *s0=P[0],*s1=P[1]; P[0]=bP0; P[1]=bP1; save_state(f); P[0]=s0; P[1]=s1; fclose(f);} }
                if(best==0) break;
            }
        }
    }
    printf("BEST %ld iters %ld\n",best,iter);
    if(outfile){
        FILE*f=fopen(outfile,"w");
        int *s0=P[0],*s1=P[1];
        P[0]=bP0; P[1]=bP1; save_state(f); P[0]=s0; P[1]=s1;
        fclose(f);
    }
    return best==0?0:2;
}
