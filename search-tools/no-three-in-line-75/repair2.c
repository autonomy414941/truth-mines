// Quota-based exact LNS repair for no-three-in-line states.
// Usage: repair2 statefile K seed seconds outfile_points
// Frees a hitting set of bad triples' rows (+ random padding to K rows), keeps frozen
// points, and backtracks to place 2 points in each freed row respecting per-column
// quotas (2 - frozen count) and the no-three-in-line condition.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>

static int n;
static int P[2][512];
static int forb[512][512];
static uint8_t occ[512][512];
static int stackbuf[8000000];
static long stacktop;
static uint64_t rngs;
static inline uint64_t rnd64(){ rngs^=rngs<<13; rngs^=rngs>>7; rngs^=rngs<<17; return rngs; }
static inline int rndint(int m){ return (int)(rnd64()%(uint64_t)m); }
static int gcd_(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }

static int present_x[1024], present_y[1024], npresent;

static void place(int x,int y){
    for(int i=0;i<npresent;i++){
        int wx=present_x[i], wy=present_y[i];
        int dx=wx-x, dy=wy-y; int g=gcd_(abs(dx),abs(dy)); int ux=dx/g, uy=dy/g;
        int sx=x, sy=y;
        while(sx-ux>=0 && sx-ux<n && sy-uy>=0 && sy-uy<n){ sx-=ux; sy-=uy; }
        for(int cx=sx, cy=sy; cx>=0 && cx<n && cy>=0 && cy<n; cx+=ux, cy+=uy){
            if((cx==x&&cy==y)||(cx==wx&&cy==wy)) continue;
            forb[cx][cy]++;
            stackbuf[stacktop++]=cx*512+cy;
        }
    }
    occ[x][y]=1; present_x[npresent]=x; present_y[npresent]=y; npresent++;
}
static void unplace(long savedtop){
    npresent--;
    occ[present_x[npresent]][present_y[npresent]]=0;
    while(stacktop>savedtop){ int c=stackbuf[--stacktop]; forb[c/512][c%512]--; }
}

static int freed_rows[512], nfreed, row_done[512];
static int quota[512];
static int sol_a[512], sol_b[512];
static long nodes, nodelimit;
static struct timespec deadline;
static int timed_out(){
    if((nodes&0x3FFF)!=0) return 0;
    struct timespec now; clock_gettime(CLOCK_MONOTONIC,&now);
    return now.tv_sec>deadline.tv_sec || (now.tv_sec==deadline.tv_sec && now.tv_nsec>deadline.tv_nsec);
}

static int feasible_cols(int r, int *out){
    int c=0;
    for(int col=0;col<n;col++)
        if(quota[col]>0 && !occ[r][col] && forb[r][col]==0) out[c++]=col;
    return c;
}

static int solve_rec(int done){
    if(done==nfreed) return 1;
    nodes++;
    if(nodes>nodelimit || timed_out()) return -1;
    // MRV row choice
    int cols[512];
    int bestr=-1, bestc=1<<30;
    int rows_left=nfreed-done;
    for(int fi=0;fi<nfreed;fi++){
        if(row_done[fi]) continue;
        int c=feasible_cols(freed_rows[fi], cols);
        if(c<2) return 0;
        if(c<bestc){ bestc=c; bestr=fi; }
    }
    // column quota feasibility: each column with quota q needs q <= rows_left (max 1/row)
    for(int col=0;col<n;col++) if(quota[col]>rows_left) return 0;
    int r=freed_rows[bestr];
    row_done[bestr]=1;
    int nc=feasible_cols(r, cols);
    // shuffle cols
    for(int s=nc-1;s>0;s--){ int j=rndint(s+1); int t=cols[s];cols[s]=cols[j];cols[j]=t; }
    for(int a=0;a<nc;a++){
        int u=cols[a];
        long st1=stacktop; place(r,u); quota[u]--;
        int cols2[512]; int nc2=feasible_cols(r, cols2);
        for(int s=nc2-1;s>0;s--){ int j=rndint(s+1); int t=cols2[s];cols2[s]=cols2[j];cols2[j]=t; }
        for(int b=0;b<nc2;b++){
            int v=cols2[b];
            long st2=stacktop; place(r,v); quota[v]--;
            sol_a[r]=u; sol_b[r]=v;
            int res=solve_rec(done+1);
            if(res==1) return 1;
            quota[v]++; unplace(st2);
            if(res==-1){ quota[u]++; unplace(st1); row_done[bestr]=0; return -1; }
        }
        quota[u]++; unplace(st1);
    }
    row_done[bestr]=0;
    return 0;
}

int main(int argc,char**argv){
    if(argc<6){ fprintf(stderr,"usage: repair2 statefile K seed seconds outfile\n"); return 1; }
    const char* statefile=argv[1]; int K=atoi(argv[2]); rngs=strtoull(argv[3],0,10)|1;
    double seconds=atof(argv[4]); const char* outfile=argv[5];
    for(int i=0;i<10;i++) rnd64();
    FILE*f=fopen(statefile,"r"); if(!f){ perror("open"); return 1; }
    if(fscanf(f,"%d",&n)!=1) return 1;
    for(int t=0;t<2;t++) for(int i=0;i<n;i++) if(fscanf(f,"%d",&P[t][i])!=1) return 1;
    fclose(f);
    int bx[1024],by[1024],brow[1024]; int nb=0;
    for(int t=0;t<2;t++) for(int i=0;i<n;i++){ bx[nb]=i; by[nb]=P[t][i]; brow[nb]=i; nb++; }
    static int trip[200000][3]; int ntrip=0;
    for(int a=0;a<nb;a++) for(int b=a+1;b<nb;b++) for(int c=b+1;c<nb;c++){
        if((bx[b]-bx[a])*(by[c]-by[a])==(by[b]-by[a])*(bx[c]-bx[a])){
            trip[ntrip][0]=brow[a]; trip[ntrip][1]=brow[b]; trip[ntrip][2]=brow[c]; ntrip++;
        }
    }
    fprintf(stderr,"input triples=%d\n",ntrip);
    if(ntrip==0){ fprintf(stderr,"already solved\n"); return 0; }
    struct timespec t0; clock_gettime(CLOCK_MONOTONIC,&t0);
    deadline=t0; deadline.tv_sec+=(time_t)seconds;
    long attempt=0;
    while(1){
        attempt++;
        int isfreed[512]={0};
        static int uncovered[200000];
        for(int i=0;i<ntrip;i++) uncovered[i]=1;
        int nunc=ntrip;
        while(nunc>0){
            int cover[512]={0};
            for(int i=0;i<ntrip;i++) if(uncovered[i]){ cover[trip[i][0]]++; cover[trip[i][1]]++; cover[trip[i][2]]++; }
            int best=-1,bestc=-1;
            for(int r=0;r<n;r++) if(!isfreed[r] && cover[r]>0){
                int score=cover[r]*1024 + (attempt>1? rndint(768):0);
                if(score>bestc){ bestc=score; best=r; }
            }
            if(best<0) break;
            isfreed[best]=1;
            for(int i=0;i<ntrip;i++) if(uncovered[i] && (trip[i][0]==best||trip[i][1]==best||trip[i][2]==best)){ uncovered[i]=0; nunc--; }
        }
        nfreed=0; for(int i=0;i<n;i++) if(isfreed[i]) freed_rows[nfreed++]=i;
        int nhit=nfreed;
        while(nfreed<K && nfreed<n){ int r=rndint(n); if(isfreed[r]) continue; isfreed[r]=1; freed_rows[nfreed++]=r; }
        memset(forb,0,sizeof(forb)); memset(occ,0,sizeof(occ)); memset(row_done,0,sizeof(row_done));
        npresent=0; stacktop=0;
        int colcount[512]={0};
        for(int t=0;t<2;t++) for(int i=0;i<n;i++) if(!isfreed[i]){ place(i,P[t][i]); colcount[P[t][i]]++; }
        for(int c=0;c<n;c++) quota[c]=2-colcount[c];
        nodes=0; nodelimit = attempt==1? 6000000L : 2500000L;
        fprintf(stderr,"attempt %ld: hit=%d freed=%d\n",attempt,nhit,nfreed);
        int res=solve_rec(0);
        fprintf(stderr,"  res=%d nodes=%ld\n",res,nodes);
        if(res==1){
            FILE*o=fopen(outfile,"w");
            fprintf(o,"points %d %d\n",2*n,n);
            for(int i=0;i<n;i++){
                if(isfreed[i]) fprintf(o,"%d %d\n%d %d\n",i,sol_a[i],i,sol_b[i]);
                else fprintf(o,"%d %d\n%d %d\n",i,P[0][i],i,P[1][i]);
            }
            fclose(o);
            printf("SOLVED\n");
            return 0;
        }
        struct timespec now; clock_gettime(CLOCK_MONOTONIC,&now);
        if(now.tv_sec>deadline.tv_sec || (now.tv_sec==deadline.tv_sec && now.tv_nsec>deadline.tv_nsec)) break;
    }
    printf("TIMEOUT\n");
    return 2;
}
