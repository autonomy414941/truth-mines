// Simulated annealing search for genus-0 thrackle maps of C_n (musquash finder).
// Same dart/rotation model as cyc.c. Usage: ./anneal n seed [restarts] [steps]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>

static int n, k, P, D;
static int partner[32][32];
static int pairId[32][32];
static int ordE[32][16];
static int posIn[32][32];
static uint64_t signMask;
static int nxt[8192];
static uint64_t rngs;
static uint64_t rnd(void){ rngs^=rngs<<13; rngs^=rngs>>7; rngs^=rngs<<17; return rngs; }
static double rndd(void){ return (rnd()>>11)*(1.0/9007199254740992.0); }
static int dartIdx(int i,int s,int d){ return (i*(k+1)+s)*2+d; }

static void buildNext(void){
    for(int t=0;t<n;t++){ int A=dartIdx(t,0,0), B=dartIdx((t-1+n)%n,k,1); nxt[A]=B; nxt[B]=A; }
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){
        int pid=pairId[i][j]; if(pid<0) continue;
        int pi=posIn[i][j]+1, pj=posIn[j][i]+1;
        int iF=dartIdx(i,pi,0), iB=dartIdx(i,pi-1,1), jF=dartIdx(j,pj,0), jB=dartIdx(j,pj-1,1);
        int cyc[4];
        if((signMask>>pid)&1ULL){ cyc[0]=iF;cyc[1]=jF;cyc[2]=iB;cyc[3]=jB; }
        else { cyc[0]=iF;cyc[1]=jB;cyc[2]=iB;cyc[3]=jF; }
        for(int t=0;t<4;t++) nxt[cyc[t]]=cyc[(t+1)&3];
    }
}
static int countFaces(int *fs){
    static char vis[8192]; memset(vis,0,(size_t)D); int nf=0;
    for(int d0=0;d0<D;d0++) if(!vis[d0]){ int d=d0,len=0; while(!vis[d]){ vis[d]=1; len++; d=nxt[d^1]; } if(fs) fs[nf]=len; nf++; }
    return nf;
}
static int evalF(void){ buildNext(); return countFaces(NULL); }
static int cmpInt(const void*a,const void*b){ return *(const int*)a-*(const int*)b; }

int main(int argc,char**argv){
    if(argc<3){ fprintf(stderr,"usage: anneal n seed [restarts] [steps]\n"); return 2; }
    n=atoi(argv[1]); rngs=strtoull(argv[2],NULL,10)*2685821657736338717ULL+1;
    int restarts=argc>3?atoi(argv[3]):200;
    int steps=argc>4?atoi(argv[4]):200000;
    k=n-3; P=0;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) pairId[i][j]=-1;
    for(int i=0;i<n;i++){ int c=0; for(int j=0;j<n;j++){ if(j==i) continue; int adj=((j-i+n)%n==1)||((i-j+n)%n==1); if(!adj) partner[i][c++]=j; } }
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ int adj=((j-i+n)%n==1)||((i-j+n)%n==1); if(!adj) pairId[i][j]=P++; }
    D=n*(k+1)*2; int Fsphere=2-(n+P)+n*(k+1);
    printf("n=%d k=%d P=%d D=%d F_sphere=%d\n",n,k,P,D,Fsphere);
    for(int r=0;r<restarts;r++){
        for(int i=0;i<n;i++){ // random perm of partners
            int a[16]; for(int q=0;q<k;q++) a[q]=partner[i][q];
            for(int q=k-1;q>0;q--){ int w=(int)(rnd()%(uint64_t)(q+1)); int tmp=a[q];a[q]=a[w];a[w]=tmp; }
            for(int q=0;q<k;q++){ ordE[i][q]=a[q]; posIn[i][a[q]]=q; }
        }
        signMask = P>=64?~0ULL:(rnd() & (P==64?~0ULL:((1ULL<<P)-1ULL)));
        int F=evalF();
        double T0=2.5, T1=0.03;
        for(int s=0;s<steps;s++){
            double T=T0*pow(T1/T0,(double)s/(double)steps);
            int moveSign = (rnd()%3==0);
            int ei=-1,qq=-1,pid=-1;
            if(moveSign){ pid=(int)(rnd()%(uint64_t)P); signMask^=(1ULL<<pid); }
            else { ei=(int)(rnd()%(uint64_t)n); qq=(int)(rnd()%(uint64_t)(k-1));
                   int a=ordE[ei][qq], b=ordE[ei][qq+1];
                   ordE[ei][qq]=b; ordE[ei][qq+1]=a; posIn[ei][a]=qq+1; posIn[ei][b]=qq; }
            int F2=evalF();
            int dF=F2-F;
            if(dF>=0 || rndd()<exp(dF/T)){ F=F2; if(F==Fsphere) goto found; }
            else { // revert
                if(moveSign) signMask^=(1ULL<<pid);
                else { int a=ordE[ei][qq], b=ordE[ei][qq+1];
                       ordE[ei][qq]=b; ordE[ei][qq+1]=a; posIn[ei][a]=qq+1; posIn[ei][b]=qq; }
            }
        }
        if(F==Fsphere) goto found;
        if(r%20==19) printf("restart %d done, last F=%d (target %d)\n",r+1,F,Fsphere);
    }
    printf("NOT FOUND\n"); return 1;
found:;
    int fs[1024]; buildNext(); int nf=countFaces(fs); qsort(fs,(size_t)nf,sizeof(int),cmpInt);
    printf("FOUND orders:");
    for(int i=0;i<n;i++){ printf(" ["); for(int q=0;q<k;q++) printf("%d%s",ordE[i][q],q+1<k?",":""); printf("]"); }
    printf(" signs=%llu faces:",(unsigned long long)signMask);
    for(int t=0;t<nf;t++) printf(" %d",fs[t]);
    printf("\n"); return 0;
}
