// Decide whether a digraph admits k pairwise disjoint feedback arc sets that partition the arcs,
// i.e. a k-colouring of arcs in which every directed cycle sees all k colours
// (equivalently: for every colour c, the arcs NOT coloured c form an acyclic digraph).
// Input lines: k n m u1 v1 ... um vm. Output: SAT <colours> / UNSAT, plus node count.
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t M;
const int MAXM=400, MAXK=12, MAXN=64;
int n, m, K;
int au[MAXM], av[MAXM], colr[MAXM];
M R[MAXK][MAXM+1][MAXN];   // R[c][depth][x] = set reachable from x in G_{-c}
long long nodes=0, nodelimit=LLONG_MAX;
static inline void add_arc(M* Rc, int u, int v){
    M add = Rc[v] | (1ull<<v);
    for(int x=0;x<n;x++) if (x==u || (Rc[x]>>u & 1)) Rc[x] |= add;
}
bool dfs(int d, int maxc){
    if(++nodes>nodelimit) throw 1;
    if (d==m) return true;
    int best=-1, bestcnt=1000; int bestforced=-1;
    for(int i=0;i<m;i++) if(colr[i]<0){
        int u=au[i], v=av[i]; int nb=0, last=-1;
        for(int c=0;c<K;c++) if(R[c][d][v]>>u&1){ nb++; last=c; if(nb>1) break; }
        if(nb>=2) return false;
        int cnt = (nb==1)?1:K;
        if(cnt<bestcnt){best=i;bestcnt=cnt;bestforced=(nb==1)?last:-1; if(cnt==1) break;}
    }
    int u=au[best], v=av[best];
    for(int c=0;c<K;c++){
        if(bestforced>=0 && c!=bestforced) continue;
        if(bestforced<0 && c>maxc+1) break;
        for(int c2=0;c2<K;c2++){ memcpy(R[c2][d+1], R[c2][d], sizeof(M)*n); if(c2!=c) add_arc(R[c2][d+1],u,v); }
        colr[best]=c;
        if(dfs(d+1, max(maxc,c))) return true;
        colr[best]=-1;
    }
    return false;
}
int main(int argc, char** argv){
    if(argc>1) nodelimit=atoll(argv[1]);
    while(true){
        int kk,nn,mm; if(scanf("%d %d %d",&kk,&nn,&mm)!=3) break;
        K=kk; n=nn; m=mm; if(n>MAXN||m>MAXM||K>MAXK){fprintf(stderr,"too big\n");return 1;}
        for(int i=0;i<m;i++) scanf("%d %d",&au[i],&av[i]);
        for(int c=0;c<K;c++) for(int x=0;x<n;x++) R[c][0][x]=0;
        for(int i=0;i<m;i++) colr[i]=-1;
        nodes=0; int res;
        try { res = dfs(0,-1)?1:0; } catch(int){ res=-1; }
        if(res==1){ printf("SAT"); for(int i=0;i<m;i++) printf(" %d",colr[i]); printf(" nodes=%lld\n",nodes);}
        else if(res==0) printf("UNSAT nodes=%lld\n",nodes);
        else printf("UNKNOWN nodes=%lld\n",nodes);
        fflush(stdout);
    }
}
