// Exhaustive check: every orientation of every planar triangulation (plantri -a input on stdin)
// admits a 3-colouring of the arcs such that the union of any two colour classes is acyclic
// (equivalently, 3 pairwise disjoint feedback arc sets).
#include <bits/stdc++.h>
using namespace std;
typedef uint32_t M;
int n, m;
vector<pair<int,int>> E;        // undirected edges
int au[600], av[600];             // current orientation of arcs (in search order)
M reachp[3][601][32];            // reach[p][depth][x]
long long nodes=0;
static inline bool add_arc(M* R, int u, int v){ // R: reach sets for pair graph; returns false if cycle
    if (u==v || (R[v]>>u & 1)) return false;
    M add = R[v] | (1u<<v);
    for(int x=0;x<n;x++) if (x==u || (R[x]>>u & 1)) R[x] |= add;
    return true;
}
// pairs: p0 = {0,1}, p1 = {0,2}, p2 = {1,2}; colour c belongs to pairs:
const int PC[3][2] = {{0,1},{0,2},{1,2}};
int order_[600];
int colr[600];
bool dfs(int k, int maxc){
    nodes++;
    if (k==m) return true;
    // MRV: pick unassigned arc with fewest allowed colours
    int best=-1, bestcnt=4, bestmask=0;
    for(int i=0;i<m;i++) if(colr[i]<0){
        int u=au[i], v=av[i];
        bool bad0 = reachp[0][k][v]>>u&1, bad1 = reachp[1][k][v]>>u&1, bad2 = reachp[2][k][v]>>u&1;
        // colour c uses pairs PC[c]; forbidden if v reaches u in either
        int mask=0;
        if(!(bad0||bad1)) mask|=1;   // colour 0: pairs 0,1
        if(!(bad0||bad2)) mask|=2;   // colour 1: pairs 0,2
        if(!(bad1||bad2)) mask|=4;   // colour 2: pairs 1,2
        int cnt=__builtin_popcount(mask);
        if(cnt<bestcnt){best=i;bestcnt=cnt;bestmask=mask; if(cnt==0) return false;}
    }
    int u=au[best], v=av[best];
    for(int c=0;c<3;c++){
        if(!(bestmask>>c&1)) continue;
        if(c>maxc+1) break;
        int p=PC[c][0], q=PC[c][1], r=3-p-q;
        memcpy(reachp[p][k+1], reachp[p][k], sizeof(M)*n); add_arc(reachp[p][k+1],u,v);
        memcpy(reachp[q][k+1], reachp[q][k], sizeof(M)*n); add_arc(reachp[q][k+1],u,v);
        memcpy(reachp[r][k+1], reachp[r][k], sizeof(M)*n);
        colr[best]=c;
        if(dfs(k+1, max(maxc,c))) { colr[best]=-1; return true; }
        colr[best]=-1;
    }
    return false;
}
bool strong(const vector<M>& out, const vector<M>& in){
    M seen=1, frontier=1;
    while(frontier){ M nf=0; for(int x=0;x<n;x++) if(frontier>>x&1) nf|=out[x]; nf&=~seen; seen|=nf; frontier=nf; }
    if(seen != (M)((1ull<<n)-1)) return false;
    seen=1; frontier=1;
    while(frontier){ M nf=0; for(int x=0;x<n;x++) if(frontier>>x&1) nf|=in[x]; nf&=~seen; seen|=nf; frontier=nf; }
    return seen == (M)((1ull<<n)-1);
}
int main(int argc, char** argv){
    long long maxorient = argc>1 ? atoll(argv[1]) : -1; // optional cap per triangulation (for testing)
    string line; long long ntri=0, norient=0, nstrong=0, nbad=0;
    while(getline(cin,line)){
        if(line.empty()) continue;
        // format: "n adj,adj,..."
        stringstream ss(line); int nn; string rest; ss>>nn>>rest; n=nn;
        vector<string> parts; {string cur; for(char ch: rest){ if(ch==','){parts.push_back(cur);cur.clear();} else cur+=ch;} parts.push_back(cur);}
        E.clear();
        for(int x=0;x<n;x++) for(char ch: parts[x]){ int y=ch-'a'; if(x<y) E.push_back({x,y}); }
        m=E.size(); ntri++;
        // arc search order: BFS-ish by edges (as given)
        for(int i=0;i<m;i++) order_[i]=i;
        long long total = 1LL<<(m-1);
        if(maxorient>=0 && total>maxorient) total=maxorient;
        for(long long mask=0; mask<total; mask++){
            vector<M> out(n,0), in(n,0);
            for(int i=0;i<m;i++){
                int u=E[i].first, v=E[i].second;
                if(i>0 && (mask>>(i-1)&1)) swap(u,v);
                au[i]=u; av[i]=v; out[u]|=1u<<v; in[v]|=1u<<u;
            }
            norient++;
            if(!strong(out,in)) continue;
            nstrong++;
            for(int p=0;p<3;p++) for(int x=0;x<n;x++) reachp[p][0][x]=0; for(int i=0;i<m;i++) colr[i]=-1;
            if(!dfs(0,-1)){
                nbad++;
                printf("COUNTEREXAMPLE n=%d arcs:",n);
                for(int i=0;i<m;i++) printf(" %d>%d",au[i],av[i]);
                printf("\n"); fflush(stdout);
            }
        }
    }
    fprintf(stderr,"triangulations=%lld orientations=%lld strong=%lld bad=%lld nodes=%lld\n",ntri,norient,nstrong,nbad,nodes);
}
