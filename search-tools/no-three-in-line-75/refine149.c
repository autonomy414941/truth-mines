// Fast points-space local search for 149-point no-three-in-line near-misses.
// Moves: relocate point within its row; swap columns of two points in different rows.
// Usage: refine149 pointsfile seconds seed outfile
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>

static int n, M;
static int px[1024], py[1024];
static int colcount[512];
static uint8_t occ[512][512];
static int primx[255][255], primy[255][255];
static int gcd_(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }
static uint64_t rngs;
static inline uint64_t rnd64(){ rngs^=rngs<<13; rngs^=rngs>>7; rngs^=rngs<<17; return rngs; }
static inline int rndint(int m){ return (int)(rnd64()%(uint64_t)m); }
static inline double rndd(){ return (rnd64()>>11)*(1.0/9007199254740992.0); }

static int dcount[255*255];
static int seen[255*255]; static int seen_token=1;
static int dlist[4096];

// triples through (x,y) formed with points in list, excluding indices ex1,ex2 (point at (x,y) itself not in list assumed distinct handling by caller)
static int tthrough(int x,int y,int ex1,int ex2, int extra_x, int extra_y, int use_extra){
    seen_token++;
    int nd=0;
    for(int j=0;j<M;j++){
        if(j==ex1||j==ex2) continue;
        int dx=px[j]-x, dy=py[j]-y;
        if(dx==0&&dy==0) continue;
        int a=primy[dx+127][dy+127], b=-primx[dx+127][dy+127];
        int sidx=(a+127)*255+(b+127);
        if(seen[sidx]!=seen_token){ seen[sidx]=seen_token; dcount[sidx]=0; dlist[nd++]=sidx; }
        dcount[sidx]++;
    }
    if(use_extra){
        int dx=extra_x-x, dy=extra_y-y;
        if(dx||dy){
            int a=primy[dx+127][dy+127], b=-primx[dx+127][dy+127];
            int sidx=(a+127)*255+(b+127);
            if(seen[sidx]!=seen_token){ seen[sidx]=seen_token; dcount[sidx]=0; dlist[nd++]=sidx; }
            dcount[sidx]++;
        }
    }
    int s=0;
    for(int t=0;t<nd;t++){ int m=dcount[dlist[t]]; s+=m*(m-1)/2; }
    return s;
}
static int on_line_count(int ax,int ay,int bx,int by,int ex1,int ex2){
    int c=0;
    for(int j=0;j<M;j++){
        if(j==ex1||j==ex2) continue;
        if((bx-ax)*(py[j]-ay)==(by-ay)*(px[j]-ax)) c++;
    }
    return c;
}

static long tabu_until[1024][512];

int main(int argc,char**argv){
    if(argc<5){ fprintf(stderr,"usage: refine149 pointsfile seconds seed outfile\n"); return 1; }
    rngs=strtoull(argv[3],0,10)|1;
    double seconds=atof(argv[2]); const char* outfile=argv[4];
    for(int i=0;i<10;i++) rnd64();
    for(int dx=-127;dx<=127;dx++) for(int dy=-127;dy<=127;dy++){
        if(dx==0&&dy==0) continue;
        int g=gcd_(abs(dx),abs(dy)); int ux=dx/g, uy=dy/g;
        if(ux<0||(ux==0&&uy<0)){ ux=-ux; uy=-uy; }
        primx[dx+127][dy+127]=ux; primy[dx+127][dy+127]=uy;
    }
    FILE*f=fopen(argv[1],"r"); if(!f){ perror("open"); return 1; }
    char word[64];
    if(fscanf(f,"%63s",word)!=1||strcmp(word,"points")!=0){ fprintf(stderr,"bad format\n"); return 1; }
    if(fscanf(f,"%d %d",&M,&n)!=2) return 1;
    for(int i=0;i<M;i++){ if(fscanf(f,"%d %d",&px[i],&py[i])!=2) return 1; }
    fclose(f);
    memset(colcount,0,sizeof(colcount)); memset(occ,0,sizeof(occ));
    for(int i=0;i<M;i++){ colcount[py[i]]++; occ[px[i]][py[i]]=1; }
    long cur=0; static int ithrough[1024];
    for(int i=0;i<M;i++){ ithrough[i]=tthrough(px[i],py[i],i,-1,0,0,0); cur+=ithrough[i]; }
    cur/=3;
    long best=cur;
    static int bx[1024], by[1024];
    memcpy(bx,px,sizeof(px)); memcpy(by,py,sizeof(py));
    fprintf(stderr,"start triples=%ld\n",cur);
    struct timespec t0; clock_gettime(CLOCK_MONOTONIC,&t0);
    long iter=0, since_best=0;
    int badidx[1024];
    while(1){
        iter++;
        if((iter&0x3FF)==0){
            fprintf(stderr,"iter %ld cur=%ld best=%ld\n",iter,cur,best);
            struct timespec now; clock_gettime(CLOCK_MONOTONIC,&now);
            double el=(now.tv_sec-t0.tv_sec)+(now.tv_nsec-t0.tv_nsec)*1e-9;
            if(el>seconds) break;
        }
        int nbad=0;
        for(int i=0;i<M;i++){ ithrough[i]=tthrough(px[i],py[i],i,-1,0,0,0); if(ithrough[i]>0) badidx[nbad++]=i; }
        if(nbad==0){ best=0; memcpy(bx,px,sizeof(px)); memcpy(by,py,sizeof(py)); break; }
        // find best move
        int btype=-1, bi=-1, bj=-1, bc=-1; long bnew=cur;
        for(int bi2=0;bi2<nbad;bi2++){
            int i=badidx[bi2]; int rx=px[i], cy=py[i];
            int oldt=ithrough[i];
            for(int c=0;c<n;c++){
                if(c==cy||occ[rx][c]||colcount[c]>=2) continue;
                if(iter<tabu_until[i][c] && cur-oldt+tthrough(rx,c,i,-1,0,0,0)>=best) continue;
                int nt_=tthrough(rx,c,i,-1,0,0,0);
                long tot=cur-oldt+nt_;
                if(tot<bnew){ bnew=tot; btype=0; bi=i; bc=c; }
            }
            // swap partners: bad points plus random sample
            static int partners[1024]; int npart=0;
            for(int q2=0;q2<nbad;q2++) partners[npart++]=badidx[q2];
            for(int q2=0;q2<24;q2++) partners[npart++]=rndint(M);
            for(int pj=0;pj<npart;pj++){
                int j=partners[pj];
                if(j==i) continue;
                int sx=px[j], sy=py[j];
                if(sx==rx||sy==cy) continue;
                if(occ[rx][sy]||occ[sx][cy]) continue;
                if(iter<tabu_until[i][sy] || iter<tabu_until[j][cy]) {
                    // still allow if it beats global best: checked below via aspiration (skip quick)
                    // (fallthrough allowed; aspiration handled by comparing to best later — simplified: skip)
                    // To keep code simple, skip tabu swaps entirely.
                    continue;
                }
                int before = tthrough(rx,cy,i,-1,0,0,0) + tthrough(sx,sy,j,i,0,0,0);
                int after = tthrough(rx,sy,i,j,sx,cy,1) + tthrough(sx,cy,j,i,0,0,0);
                long tot=cur-before+after;
                if(tot<bnew){ bnew=tot; btype=1; bi=i; bj=j; }
            }
        }
        if(btype>=0 && bnew<cur){
            if(btype==0){
                occ[px[bi]][py[bi]]=0; colcount[py[bi]]--;
                tabu_until[bi][py[bi]]=iter+40+rndint(40);
                py[bi]=bc; occ[px[bi]][bc]=1; colcount[bc]++;
            } else {
                occ[px[bi]][py[bi]]=0; occ[px[bj]][py[bj]]=0;
                tabu_until[bi][py[bi]]=iter+40+rndint(40);
                tabu_until[bj][py[bj]]=iter+40+rndint(40);
                int t=py[bi]; py[bi]=py[bj]; py[bj]=t;
                occ[px[bi]][py[bi]]=1; occ[px[bj]][py[bj]]=1;
            }
            cur=bnew;
            if(cur<best){
                best=cur; memcpy(bx,px,sizeof(px)); memcpy(by,py,sizeof(py)); since_best=0;
                fprintf(stderr,"iter %ld triples=%ld\n",iter,best);
                FILE*o=fopen(outfile,"w");
                if(o){ fprintf(o,"points %d %d\n",M,n);
                    static int ord[1024]; for(int i=0;i<M;i++) ord[i]=bx[i]*512+by[i];
                    for(int i=0;i<M;i++) for(int j=i+1;j<M;j++) if(ord[j]<ord[i]){ int t=ord[i];ord[i]=ord[j];ord[j]=t; }
                    for(int i=0;i<M;i++) fprintf(o,"%d %d\n",ord[i]/512,ord[i]%512);
                    fclose(o); }
                if(best==0) break;
            } else since_best++;
        } else {
            // perturb: few random relocations of bad points
            for(int s2=0;s2<3;s2++){
                int i=badidx[rndint(nbad)];
                int rx=px[i], cy=py[i];
                int cands[512], nc=0;
                for(int c=0;c<n;c++) if(c!=cy && !occ[rx][c] && colcount[c]<2) cands[nc++]=c;
                if(!nc) continue;
                int c=cands[rndint(nc)];
                occ[rx][cy]=0; colcount[cy]--;
                tabu_until[i][cy]=iter+40+rndint(40);
                py[i]=c; occ[rx][c]=1; colcount[c]++;
            }
            long s=0; for(int i=0;i<M;i++) s+=tthrough(px[i],py[i],i,-1,0,0,0);
            cur=s/3;
            if(cur<best){ best=cur; memcpy(bx,px,sizeof(px)); memcpy(by,py,sizeof(py)); }
            since_best++;
        }
        if(since_best>3000){ // restart from best with bigger perturbation
            memcpy(px,bx,sizeof(px)); memcpy(py,by,sizeof(py));
            memset(colcount,0,sizeof(colcount)); memset(occ,0,sizeof(occ));
            for(int i=0;i<M;i++){ colcount[py[i]]++; occ[px[i]][py[i]]=1; }
            for(int s2=0;s2<10;s2++){
                int i=rndint(M); int rx=px[i], cy=py[i];
                int cands[512], nc=0;
                for(int c=0;c<n;c++) if(c!=cy && !occ[rx][c] && colcount[c]<2) cands[nc++]=c;
                if(!nc) continue;
                int c=cands[rndint(nc)];
                occ[rx][cy]=0; colcount[cy]--; py[i]=c; occ[rx][c]=1; colcount[c]++;
            }
            long s=0; for(int i=0;i<M;i++) s+=tthrough(px[i],py[i],i,-1,0,0,0);
            cur=s/3; since_best=0;
        }
    }
    printf("BEST %ld iters %ld\n",best,iter);
    FILE*o=fopen(outfile,"w");
    if(o){ fprintf(o,"points %d %d\n",M,n);
        static int ord[1024]; for(int i=0;i<M;i++) ord[i]=bx[i]*512+by[i];
        for(int i=0;i<M;i++) for(int j=i+1;j<M;j++) if(ord[j]<ord[i]){ int t=ord[i];ord[i]=ord[j];ord[j]=t; }
        for(int i=0;i<M;i++) fprintf(o,"%d %d\n",ord[i]/512,ord[i]%512);
        fclose(o); }
    return best==0?0:2;
}
