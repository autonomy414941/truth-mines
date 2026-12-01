// Local search for a K-colouring of the non-zero residues mod P with no monochromatic solution of
// x + b y + c z = 0 (mod P).  usage: slsmod b c P K seed seconds   (N below is P - 1)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
static uint64_t s[2];
static inline uint64_t rnd(void){uint64_t x=s[0],y=s[1];s[0]=y;x^=x<<23;s[1]=x^y^(x>>17)^(y>>26);return s[1]+y;}
int main(int argc,char**argv){
  if(argc<7){fprintf(stderr,"args\n");return 2;}
  long b=atol(argv[1]),c=atol(argv[2]),P=atol(argv[3]);int N=(int)P-1,K=atoi(argv[4]);
  s[0]=strtoull(argv[5],0,10)*0x9E3779B97F4A7C15ULL+1;s[1]=s[0]^0xDEADBEEFCAFEF00DULL;for(int i=0;i<20;i++)rnd();
  double limit=atof(argv[6]);
  // triples
  int cap=1<<20,m=0;int(*t)[3]=malloc(sizeof(int[3])*cap);int*sz=malloc(sizeof(int)*cap);
  for(int y=1;y<=N;y++)for(int z=1;z<=N;z++){long x=(P-(b*(long)y+c*(long)z)%P)%P;if(x==0)continue;
    if(m==cap){cap*=2;t=realloc(t,sizeof(int[3])*cap);sz=realloc(sz,sizeof(int)*cap);}
    int v[3]={(int)x,y,z},k=0,u[3];for(int i=0;i<3;i++){int dup=0;for(int j=0;j<k;j++)if(u[j]==v[i])dup=1;if(!dup)u[k++]=v[i];}
    if(k==1){fprintf(stderr,"regular equation\n");return 2;}
    for(int i=0;i<3;i++)t[m][i]=i<k?u[i]:0;sz[m]=k;m++;}
  int*deg=calloc(N+2,sizeof(int));for(int i=0;i<m;i++)for(int j=0;j<sz[i];j++)deg[t[i][j]]++;
  int*off=malloc(sizeof(int)*(N+2));off[1]=0;for(int n=1;n<=N;n++)off[n+1]=off[n]+deg[n];
  int*adj=malloc(sizeof(int)*off[N+1]);int*fill=calloc(N+2,sizeof(int));
  for(int i=0;i<m;i++)for(int j=0;j<sz[i];j++){int n=t[i][j];adj[off[n]+fill[n]++]=i;}
  unsigned char*col=malloc(N+1),*best=malloc(N+1);
  for(int n=1;n<=N;n++)col[n]=rnd()%K;
  if(argc>7){FILE*f=fopen(argv[7],"r");int ch,n=1;while(f&&(ch=fgetc(f))!=EOF&&n<=N)if(ch>='0'&&ch<'0'+K)col[n++]=ch-'0';if(f)fclose(f);}
  int*pos=malloc(sizeof(int)*m),*vl=malloc(sizeof(int)*m),nv=0;
  #define MONO(i) (col[t[i][0]]==col[t[i][1]]&&(sz[i]==2||col[t[i][1]]==col[t[i][2]]))
  for(int i=0;i<m;i++){pos[i]=-1;if(MONO(i)){pos[i]=nv;vl[nv++]=i;}}
  long*tabu=calloc((size_t)(N+1)*K,sizeof(long));int bestv=nv;memcpy(best,col,N+1);
  clock_t t0=clock();long step=0;int cnt[16];
  while(nv>0){
    if((step&1023)==0&&(double)(clock()-t0)/CLOCKS_PER_SEC>limit)break;
    step++;int T=vl[rnd()%nv];int bv=-1,bk=-1,bd=1<<30,nb=0;
    for(int j=0;j<sz[T];j++){int v=t[T][j];for(int k=0;k<K;k++)cnt[k]=0;
      for(int e=off[v];e<off[v+1];e++){int i=adj[e];int q=-1,ok=1;for(int r=0;r<sz[i];r++){int w=t[i][r];if(w==v)continue;if(q<0)q=col[w];else if(col[w]!=q)ok=0;}if(ok)cnt[q]++;}
      for(int k=0;k<K;k++){if(k==col[v])continue;int d=cnt[k]-cnt[col[v]];
        if(tabu[(size_t)v*K+k]>step&&nv+d>=bestv)continue;
        if(d<bd){bd=d;bv=v;bk=k;nb=1;}else if(d==bd&&rnd()%(++nb)==0){bv=v;bk=k;}}}
    if(bv<0||rnd()%100<2){bv=t[T][rnd()%sz[T]];do bk=rnd()%K;while(bk==col[bv]);}
    int old=col[bv];
    for(int e=off[bv];e<off[bv+1];e++){int i=adj[e];if(pos[i]>=0){int p=pos[i];int l=vl[--nv];vl[p]=l;pos[l]=p;pos[i]=-1;}}
    col[bv]=bk;
    for(int e=off[bv];e<off[bv+1];e++){int i=adj[e];if(MONO(i)){pos[i]=nv;vl[nv++]=i;}}
    tabu[(size_t)bv*K+old]=step+10+rnd()%20;
    if(nv<bestv){bestv=nv;memcpy(best,col,N+1);}
  }
  // recheck the best colouring from the definition
  long bad=0;for(long x=1;x<=N;x++)for(long y=1;y<=N;y++)for(long z=1;z<=N;z++){if(best[x]!=best[y]||best[y]!=best[z])continue;if((x+b*y+c*z)%P==0)bad++;}
  printf("p %ld b %ld c %ld K %d seed %s triples %d steps %ld sec %.0f best %d recheck_bad %ld\n",P,b,c,K,argv[5],m,step,(double)(clock()-t0)/CLOCKS_PER_SEC,bestv,bad);
  if(bad==0){for(int n=1;n<=N;n++)putchar('0'+best[n]);putchar('\n');}
  return 0;}
