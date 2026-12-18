// Randomized backtracking construction of half-turn (rot2) symmetric
// no-three-in-line 2n configurations for odd n.
// Usage: construct_rot2 n seed seconds outfile_points
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>

static int n, mid, nslots;
static int forb[512][512];
static uint8_t occ[512][512];
static int stackbuf[16000000];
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

static int coluse[512];
static int sol_a[512], sol_b[512]; // per slot
static long nodes, nodelimit;
static struct timespec deadline;
static int timed_out(){
    if((nodes&0x3FFF)!=0) return 0;
    struct timespec now; clock_gettime(CLOCK_MONOTONIC,&now);
    return now.tv_sec>deadline.tv_sec || (now.tv_sec==deadline.tv_sec && now.tv_nsec>deadline.tv_nsec);
}

// try place orbit for slot s with columns a,b (a<=b for middle encoding b=unused)
static int slot_pts(int s,int a,int b,int *xs,int *ys){
    if(s<mid){ // row pair s, n-1-s
        xs[0]=s; ys[0]=a; xs[1]=s; ys[1]=b;
        xs[2]=n-1-s; ys[2]=n-1-a; xs[3]=n-1-s; ys[3]=n-1-b;
        return 4;
    } else {
        xs[0]=mid; ys[0]=a; xs[1]=mid; ys[1]=n-1-a;
        return 2;
    }
}

static int solve_rec(int s){
    if(s==nslots) return 1;
    nodes++;
    if(nodes>nodelimit || timed_out()) return -1;
    // candidate first columns in random order
    int firsts[512], nf=0;
    if(s<mid){ for(int a=0;a<n;a++) firsts[nf++]=a; }
    else { for(int a=0;a<mid;a++) firsts[nf++]=a; }
    for(int i=nf-1;i>0;i--){ int j=rndint(i+1); int t=firsts[i];firsts[i]=firsts[j];firsts[j]=t; }
    int xs[4],ys[4];
    for(int fi=0;fi<nf;fi++){
        int a=firsts[fi];
        if(s>=mid){
            // middle row: pair (a, n-1-a)
            if(coluse[a]>=2||coluse[n-1-a]>=2) continue;
            int np=slot_pts(s,a,0,xs,ys);
            long st=stacktop; int ok=1, placed=0;
            long sts[4];
            for(int k=0;k<np;k++){ if(!cell_ok(xs[k],ys[k])){ ok=0; break; } sts[k]=stacktop; place(xs[k],ys[k]); placed++; }
            if(ok){
                coluse[a]++; coluse[n-1-a]++;
                sol_a[s]=a;
                int res=solve_rec(s+1);
                if(res==1) return 1;
                coluse[a]--; coluse[n-1-a]--;
                if(res==-1){ while(placed>0){ placed--; unplace(sts[placed]); } return -1; }
            }
            while(placed>0){ placed--; unplace(sts[placed]); }
            (void)st;
            continue;
        }
        // row pair: need second column b != a
        // quick quota precheck for a as first point: cells (s,a) and (n-1-s,n-1-a)
        if(coluse[a]>=2 || coluse[n-1-a]>=2) continue;
        if(a==n-1-a && coluse[a]>=1) continue; // center column takes 2 at once
        if(!cell_ok(s,a) || !cell_ok(n-1-s,n-1-a)) continue;
        long stA=stacktop;
        place(s,a); coluse[a]++;
        long stA2=stacktop; place(n-1-s,n-1-a); coluse[n-1-a]++;
        // second column options random order
        int secs[512], ns=0;
        for(int b=0;b<n;b++) if(b!=a) secs[ns++]=b;
        for(int i=ns-1;i>0;i--){ int j=rndint(i+1); int t=secs[i];secs[i]=secs[j];secs[j]=t; }
        int done=0;
        for(int si=0;si<ns && !done;si++){
            int b=secs[si];
            if(coluse[b]>=2 || coluse[n-1-b]>=2) continue;
            if(b==n-1-b && coluse[b]>=1) continue;
            if(!cell_ok(s,b) || !cell_ok(n-1-s,n-1-b)) continue;
            long stB=stacktop; place(s,b); coluse[b]++;
            long stB2=stacktop; place(n-1-s,n-1-b); coluse[n-1-b]++;
            sol_a[s]=a; sol_b[s]=b;
            int res=solve_rec(s+1);
            if(res==1) return 1;
            coluse[n-1-b]--; unplace(stB2);
            coluse[b]--; unplace(stB);
            if(res==-1) done=2;
        }
        coluse[n-1-a]--; unplace(stA2);
        coluse[a]--; unplace(stA);
        if(done==2) return -1;
    }
    return 0;
}

int main(int argc,char**argv){
    if(argc<5){ fprintf(stderr,"usage: construct_rot2 n seed seconds outfile\n"); return 1; }
    n=atoi(argv[1]); rngs=strtoull(argv[2],0,10)|1;
    double seconds=atof(argv[3]); const char* outfile=argv[4];
    if(n%2==0){ fprintf(stderr,"odd n only\n"); return 1; }
    mid=n/2; nslots=mid+1;
    for(int i=0;i<10;i++) rnd64();
    struct timespec t0; clock_gettime(CLOCK_MONOTONIC,&t0);
    deadline=t0; deadline.tv_sec+=(time_t)seconds;
    long attempt=0;
    while(1){
        attempt++;
        memset(forb,0,sizeof(forb)); memset(occ,0,sizeof(occ)); memset(coluse,0,sizeof(coluse));
        npresent=0; stacktop=0; nodes=0;
        nodelimit = attempt==1? 20000000L : 3000000L;
        int res=solve_rec(0);
        fprintf(stderr,"attempt %ld res=%d nodes=%ld\n",attempt,res,nodes);
        if(res==1){
            FILE*o=fopen(outfile,"w");
            fprintf(o,"points %d %d\n",2*n,n);
            int xs[4],ys[4];
            for(int s=0;s<nslots;s++){
                int np=slot_pts(s,sol_a[s],sol_b[s],xs,ys);
                for(int k=0;k<np;k++) fprintf(o,"%d %d\n",xs[k],ys[k]);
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
