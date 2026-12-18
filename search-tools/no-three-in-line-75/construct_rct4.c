// Randomized MRV backtracking construction of rct4-symmetric
// no-three-in-line 2n configurations for odd n.
// rct4: invariant under 180-degree rotation; invariant under 90-degree rotation
// for points off the two long diagonals. Orbits: size 4 off diagonals, size 2 on.
// Usage: construct_rct4 n seed seconds outfile_points
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>

static int n, mid;
static int forb[512][512];
static uint8_t occ[512][512];
static int stackbuf[32000000];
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
static inline int cell_ok(int x,int y){ return !occ[x][y] && forb[x][y]==0; }

// orbits
#define MAXORB 8192
static int orb_ncell[MAXORB];
static int orb_cells[MAXORB][4]; // packed x*512+y
static int norb;
static int orb_by_row[512][256];
static int orb_by_row_cnt[512];
static int rowfill[512];
static int chosen[MAXORB]; static int nchosen;

static long nodes, nodelimit;
static struct timespec deadline;
static int timed_out(){
    if((nodes&0x3FF)!=0) return 0;
    struct timespec now; clock_gettime(CLOCK_MONOTONIC,&now);
    return now.tv_sec>deadline.tv_sec || (now.tv_sec==deadline.tv_sec && now.tv_nsec>deadline.tv_nsec);
}

static void add_orbit(int *cells,int k){
    int id=norb++;
    orb_ncell[id]=k;
    int seenrows[4]; int nsr=0;
    for(int i=0;i<k;i++){
        orb_cells[id][i]=cells[i];
        int r=cells[i]/512;
        int dup=0; for(int j=0;j<nsr;j++) if(seenrows[j]==r) dup=1;
        if(!dup){ seenrows[nsr++]=r; orb_by_row[r][orb_by_row_cnt[r]++]=id; }
    }
}
static void build_orbits(){
    norb=0; memset(orb_by_row_cnt,0,sizeof(orb_by_row_cnt));
    // A-orbits: reps (r,c), 0<=r<mid, r<c<n-1-r
    for(int r=0;r<mid;r++){
        for(int c=r+1;c<n-1-r;c++){
            int cells[4]={
                r*512+c,
                c*512+(n-1-r),
                (n-1-r)*512+(n-1-c),
                (n-1-c)*512+r
            };
            add_orbit(cells,4);
        }
    }
    // B-orbits: main diagonal (r,r)-(n-1-r,n-1-r), anti (r,n-1-r)-(n-1-r,r), r<mid
    for(int r=0;r<mid;r++){
        int c1[2]={r*512+r,(n-1-r)*512+(n-1-r)};
        add_orbit(c1,2);
        int c2[2]={r*512+(n-1-r),(n-1-r)*512+r};
        add_orbit(c2,2);
    }
}

static int orbit_feasible(int o){
    // all cells free and not forbidden; rowfill headroom per distinct row
    int k=orb_ncell[o];
    for(int i=0;i<k;i++){
        int x=orb_cells[o][i]/512, y=orb_cells[o][i]%512;
        if(!cell_ok(x,y)) return 0;
    }
    // count per row
    for(int i=0;i<k;i++){
        int r=orb_cells[o][i]/512; int cnt=0;
        for(int j=0;j<k;j++) if(orb_cells[o][j]/512==r) cnt++;
        if(rowfill[r]+cnt>2) return 0;
    }
    return 1;
}

static int solve_rec(){
    // find MRV row
    int bestr=-1, bestcnt=1<<30;
    int feas[256];
    for(int r=0;r<n;r++){
        if(rowfill[r]>=2) continue;
        int cnt=0;
        for(int i=0;i<orb_by_row_cnt[r];i++) if(orbit_feasible(orb_by_row[r][i])) cnt++;
        if(cnt==0) return 0;
        if(cnt<bestcnt){ bestcnt=cnt; bestr=r; }
    }
    if(bestr<0) return 1; // all rows full
    nodes++;
    if(nodes>nodelimit || timed_out()) return -1;
    int nf=0;
    for(int i=0;i<orb_by_row_cnt[bestr];i++){
        int o=orb_by_row[bestr][i];
        if(orbit_feasible(o)) feas[nf++]=o;
    }
    // random order
    for(int i=nf-1;i>0;i--){ int j=rndint(i+1); int t=feas[i];feas[i]=feas[j];feas[j]=t; }
    for(int fi=0;fi<nf;fi++){
        int o=feas[fi]; int k=orb_ncell[o];
        long sts[4]; int placed=0, ok=1;
        for(int i=0;i<k;i++){
            int x=orb_cells[o][i]/512, y=orb_cells[o][i]%512;
            if(!cell_ok(x,y)){ ok=0; break; }
            sts[i]=stacktop; place(x,y); rowfill[x]++; placed++;
        }
        if(ok){
            chosen[nchosen++]=o;
            int res=solve_rec();
            if(res==1) return 1;
            nchosen--;
            while(placed>0){ placed--; int x=orb_cells[o][placed]/512; rowfill[x]--; unplace(sts[placed]); }
            if(res==-1) return -1;
        } else {
            while(placed>0){ placed--; int x=orb_cells[o][placed]/512; rowfill[x]--; unplace(sts[placed]); }
        }
    }
    return 0;
}

int main(int argc,char**argv){
    if(argc<5){ fprintf(stderr,"usage: construct_rct4 n seed seconds outfile\n"); return 1; }
    n=atoi(argv[1]); rngs=strtoull(argv[2],0,10)|1;
    double seconds=atof(argv[3]); const char* outfile=argv[4];
    if(n%2==0){ fprintf(stderr,"odd n only\n"); return 1; }
    mid=n/2;
    for(int i=0;i<10;i++) rnd64();
    build_orbits();
    fprintf(stderr,"orbits=%d\n",norb);
    struct timespec t0; clock_gettime(CLOCK_MONOTONIC,&t0);
    deadline=t0; deadline.tv_sec+=(time_t)seconds;
    long attempt=0;
    while(1){
        attempt++;
        memset(forb,0,sizeof(forb)); memset(occ,0,sizeof(occ)); memset(rowfill,0,sizeof(rowfill));
        npresent=0; stacktop=0; nodes=0; nchosen=0;
        nodelimit = attempt==1? 40000000L : 4000000L;
        int res=solve_rec();
        fprintf(stderr,"attempt %ld res=%d nodes=%ld points=%d\n",attempt,res,nodes,npresent);
        if(res==1){
            FILE*o=fopen(outfile,"w");
            fprintf(o,"points %d %d\n",npresent,n);
            // collect points sorted
            int pts[1024];
            for(int i=0;i<npresent;i++) pts[i]=present_x[i]*512+present_y[i];
            for(int i=0;i<npresent;i++) for(int j=i+1;j<npresent;j++) if(pts[j]<pts[i]){ int t=pts[i];pts[i]=pts[j];pts[j]=t; }
            for(int i=0;i<npresent;i++) fprintf(o,"%d %d\n",pts[i]/512,pts[i]%512);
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
