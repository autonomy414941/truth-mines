// focused local search for periodic identifying codes: N vars, constraints = clauses (OR of vars).
// Fixed cardinality k. Minimize #unsat clauses via swap moves (tabu + random walk).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
int N,M,K; int *cl_start,*cl_lits; int *occ_start,*occ_list;
int main(int argc,char**argv){
  // input file: N M K then M lines: len lits...
  FILE*f=fopen(argv[1],"r"); double tl=atof(argv[2]); unsigned seed=atoi(argv[3]);
  srand(seed);
  if(fscanf(f,"%d %d %d",&N,&M,&K)!=3) return 1;
  cl_start=malloc((M+1)*sizeof(int)); int cap=M*64; cl_lits=malloc(cap*sizeof(int)); int pos=0;
  for(int i=0;i<M;i++){int L; if(fscanf(f,"%d",&L)!=1) return 1; cl_start[i]=pos; for(int j=0;j<L;j++){if(fscanf(f,"%d",&cl_lits[pos++])!=1) return 1;}}
  cl_start[M]=pos;
  int *deg=calloc(N,sizeof(int)); for(int i=0;i<pos;i++) deg[cl_lits[i]]++;
  occ_start=malloc((N+1)*sizeof(int)); occ_start[0]=0; for(int v=0;v<N;v++) occ_start[v+1]=occ_start[v]+deg[v];
  occ_list=malloc(pos*sizeof(int)); int *fill=calloc(N,sizeof(int));
  for(int i=0;i<M;i++) for(int j=cl_start[i];j<cl_start[i+1];j++){int v=cl_lits[j]; occ_list[occ_start[v]+fill[v]++]=i;}
  char *x=calloc(N,1); int *cnt=calloc(M,sizeof(int));
  // random init with K ones
  int *perm=malloc(N*sizeof(int)); for(int i=0;i<N;i++)perm[i]=i;
  for(int i=N-1;i>0;i--){int j=rand()%(i+1);int t=perm[i];perm[i]=perm[j];perm[j]=t;}
  if(argc>4){ FILE*g=fopen(argv[4],"r"); int v,c=0; while(fscanf(g,"%d",&v)==1){ if(c<K){x[v]=1;c++;} } fclose(g);
    for(int i=0;i<N && c<K;i++) if(!x[perm[i]]){x[perm[i]]=1;c++;} }
  else for(int i=0;i<K;i++) x[perm[i]]=1;
  for(int i=0;i<M;i++){cnt[i]=0; for(int j=cl_start[i];j<cl_start[i+1];j++) cnt[i]+=x[cl_lits[j]];}
  // unsat list
  int *unsat=malloc(M*sizeof(int)), *upos=malloc(M*sizeof(int)); int nun=0;
  for(int i=0;i<M;i++){ if(cnt[i]==0){upos[i]=nun; unsat[nun++]=i;} else upos[i]=-1; }
  // break[v] for selected v: #clauses with cnt==1 containing v ; make[v] for unselected: #unsat clauses containing v
  long long *tabu=calloc(N,sizeof(long long)); long long it=0; int best=nun;
  clock_t t0=clock();
  #define ADD_UNSAT(c) {upos[c]=nun; unsat[nun++]=c;}
  #define DEL_UNSAT(c) {int p_=upos[c]; int last=unsat[--nun]; unsat[p_]=last; upos[last]=p_; upos[c]=-1;}
  int *ones=malloc(K*sizeof(int)); int *opos=malloc(N*sizeof(int)); int no=0;
  for(int v=0;v<N;v++){ if(x[v]){opos[v]=no; ones[no++]=v;} else opos[v]=-1;}
  while(nun>0){
    it++;
    if((it&1023)==0){ if((double)(clock()-t0)/CLOCKS_PER_SEC>tl) break; }
    // pick random unsat clause, choose var to add (unselected, in clause)
    int c=unsat[rand()%nun];
    int addv=-1; int bestmake=-1;
    for(int j=cl_start[c];j<cl_start[c+1];j++){int v=cl_lits[j]; if(x[v]) continue; int mk=0; for(int q=occ_start[v];q<occ_start[v+1];q++) if(cnt[occ_list[q]]==0) mk++;
      int score=mk*16 + (rand()&15); if(tabu[v]>it) score-=1000; if(score>bestmake){bestmake=score; addv=v;}}
    if(addv<0) continue;
    // add it
    x[addv]=1; for(int q=occ_start[addv];q<occ_start[addv+1];q++){int cc=occ_list[q]; if(cnt[cc]==0) DEL_UNSAT(cc); cnt[cc]++;}
    opos[addv]=no; ones[no++]=addv;
    // choose var to remove: minimize break (clauses with cnt==1 containing it), random tie, not tabu, not addv
    int remv=-1; int bestbr=1<<30;
    if(rand()%100<3){ do{remv=ones[rand()%no];}while(remv==addv); }
    else for(int i=0;i<no;i++){int v=ones[i]; if(v==addv) continue; int br=0; for(int q=occ_start[v];q<occ_start[v+1];q++) if(cnt[occ_list[q]]==1) br++;
      int sc=br*16+(rand()&15); if(tabu[v]>it) sc+=1000; if(sc<bestbr){bestbr=sc; remv=v;}}
    x[remv]=0; for(int q=occ_start[remv];q<occ_start[remv+1];q++){int cc=occ_list[q]; cnt[cc]--; if(cnt[cc]==0) ADD_UNSAT(cc);}
    {int p_=opos[remv]; int last=ones[--no]; ones[p_]=last; opos[last]=p_; opos[remv]=-1;}
    tabu[remv]=it+3+rand()%5; tabu[addv]=it+2+rand()%3;
    if(nun<best){best=nun;}
  }
  printf("%s %lld %d %.1f\n", nun==0?"SAT":"UNKNOWN", it, best, (double)(clock()-t0)/CLOCKS_PER_SEC);
  if(nun==0){ for(int v=0;v<N;v++) if(x[v]) printf("%d ",v); printf("\n"); }
  return 0;
}
