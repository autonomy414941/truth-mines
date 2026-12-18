// For each undirected graph (graph6 on stdin; max degree <= 3 assumed), enumerate all orientations
// (first edge fixed, by global reversal symmetry) with directed girth >= G and strong connectivity,
// and test whether the arcs split into K feedback arc sets (every directed cycle sees all K colours).
// Reports orientations that are UNSAT or UNKNOWN (node limit).
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t M;
const int MAXM=96, MAXK=12, MAXN=64;
int G=6, K=6, RATIO=7; long long nodelimit=20000000;
int n, m;
int eu[MAXM], ev[MAXM];
// orientation state
int dirv[MAXM];            // 0: eu->ev, 1: ev->eu
vector<int> outa[MAXN];   // current out-neighbours
int indeg[MAXN], outdeg[MAXN], totdeg[MAXN];
// solver state
int au[MAXM], av[MAXM], colr[MAXM];
M R[MAXK][MAXM+1][MAXN];
long long nodes=0;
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
// is there a directed path from s to t of length <= L in current partial orientation?
bool shortpath(int s, int t, int L){
    if(s==t) return true;
    M frontier=1ull<<s, seen=frontier;
    for(int step=0; step<L; step++){
        M nf=0;
        for(int x=0;x<n;x++) if(frontier>>x&1) for(int y: outa[x]) nf|=1ull<<y;
        if(nf>>t&1) return true;
        nf&=~seen; seen|=nf; frontier=nf; if(!frontier) return false;
    }
    return false;
}
long long cnt_orient=0, cnt_strong=0, cnt_bad=0, cnt_unknown=0, graphs=0;
long long totalnodes=0;
string g6line;
bool strong(){
    vector<M> o(n,0), in(n,0);
    for(int x=0;x<n;x++) for(int y: outa[x]){ o[x]|=1ull<<y; in[y]|=1ull<<x; }
    M full = (n==64)?~0ull:((1ull<<n)-1);
    for(int pass=0;pass<2;pass++){
        vector<M>& adj = pass?in:o;
        M seen=1, fr=1;
        while(fr){ M nf=0; for(int x=0;x<n;x++) if(fr>>x&1) nf|=adj[x]; nf&=~seen; seen|=nf; fr=nf; }
        if(seen!=full) return false;
    }
    return true;
}
// remaining (unoriented) degree at each vertex, used to prune vertices that can no longer get in/out arcs
int remdeg[MAXN];
void rec(int i){
    if(i==m){
        cnt_orient++;
        if(!strong()) return;
        cnt_strong++;
        for(int j=0;j<m;j++){ if(dirv[j]==0){au[j]=eu[j];av[j]=ev[j];} else {au[j]=ev[j];av[j]=eu[j];} }
        int t = m/RATIO + 1;   // want fas >= t  (i.e. fas/m > 1/RATIO)
        // decide whether there is a FAS of size <= t-1
        vector<char> rem(m,0);
        vector<vector<pair<int,int>>> adj(n); for(int j=0;j<m;j++) adj[au[j]].push_back({av[j],j});
        function<bool(vector<int>&)> shortcyc=[&](vector<int>& cyc)->bool{
            int best=1<<30; vector<int> bc;
            for(int s=0;s<n;s++){
                vector<int> dist(n,-1), par(n,-1); deque<int> q; dist[s]=0; q.push_back(s);
                while(!q.empty()){ int x=q.front(); q.pop_front(); if(dist[x]+1>=best) break;
                    for(auto [y,j]: adj[x]) if(!rem[j]){
                        if(y==s){ if(dist[x]+1<best){ best=dist[x]+1; bc.clear(); bc.push_back(j); int w=x; while(w!=s){ bc.push_back(par[w]); w=au[par[w]]; } } }
                        else if(dist[y]<0){ dist[y]=dist[x]+1; par[y]=j; q.push_back(y);} }
                }
            }
            cyc=bc; return !bc.empty();
        };
        function<bool(int)> hasfas=[&](int k)->bool{
            vector<int> cyc; if(!shortcyc(cyc)) return true; if(k==0) return false;
            nodes++;
            for(int j: cyc){ rem[j]=1; bool r=hasfas(k-1); rem[j]=0; if(r) return true; }
            return false;
        };
        nodes=0;
        int res = hasfas(t-1) ? 1 : 0;   // res==0 means fas >= t : interesting
        totalnodes+=nodes;
        if(res!=1){
            if(res==0) cnt_bad++; else cnt_unknown++;
            printf("%s n=%d m=%d arcs:", res==0?"UNSAT":"UNKNOWN", n, m);
            for(int j=0;j<m;j++) printf(" %d>%d", au[j], av[j]);
            printf(" g6=%s\n", g6line.c_str()); fflush(stdout);
        }
        return;
    }
    int u=eu[i], v=ev[i];
    for(int d=0; d<2; d++){
        if(i==0 && d==1) break;
        int a = d? v:u, b = d? u:v;   // arc a->b
        // girth: no path b->a of length <= G-2
        if(shortpath(b, a, G-2)) continue;
        // strong-connectivity necessary condition: after this, every vertex with no remaining edges must have in>=1 and out>=1
        remdeg[u]--; remdeg[v]--; outdeg[a]++; indeg[b]++; outa[a].push_back(b);
        bool ok=true;
        for(int x: {u,v}) if(remdeg[x]==0 && (indeg[x]==0 || outdeg[x]==0)) ok=false;
        if(ok){ dirv[i]=d; rec(i+1); }
        outa[a].pop_back(); remdeg[u]++; remdeg[v]++; outdeg[a]--; indeg[b]--;
    }
}
int main(int argc, char** argv){
    if(argc>1) G=atoi(argv[1]);
    if(argc>2) K=atoi(argv[2]);
    if(argc>3) nodelimit=atoll(argv[3]);
    if(argc>4) RATIO=atoi(argv[4]);
    char buf[4096];
    while(fgets(buf,sizeof buf,stdin)){
        g6line=buf; while(!g6line.empty() && (g6line.back()=='\n'||g6line.back()=='\r')) g6line.pop_back();
        // decode graph6
        const char* p=buf; if(*p=='>') continue;
        n = *p++ - 63;
        vector<vector<int>> adj(n, vector<int>(n,0));
        int bit=0; int val=0;
        for(int j=1;j<n;j++) for(int i=0;i<j;i++){
            if(bit==0){ val=*p++-63; bit=6; }
            bit--; if(val>>bit&1){ adj[i][j]=adj[j][i]=1; }
        }
        // BFS edge order from vertex 0
        vector<int> ord, seen(n,0); ord.push_back(0); seen[0]=1;
        for(size_t h=0; h<ord.size(); h++){ int x=ord[h]; for(int y=0;y<n;y++) if(adj[x][y]&&!seen[y]){seen[y]=1; ord.push_back(y);} }
        vector<int> pos(n); for(int i=0;i<n;i++) pos[ord[i]]=i;
        m=0;
        // edges sorted by (max pos, min pos)
        vector<array<int,3>> es;
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(adj[i][j]) es.push_back({max(pos[i],pos[j]), min(pos[i],pos[j]), 0});
        sort(es.begin(), es.end());
        for(auto& e: es){ eu[m]=ord[e[1]]; ev[m]=ord[e[0]]; m++; }
        for(int x=0;x<n;x++){ outa[x].clear(); indeg[x]=outdeg[x]=0; remdeg[x]=0; }
        for(int j=0;j<m;j++){ remdeg[eu[j]]++; remdeg[ev[j]]++; }
        graphs++;
        rec(0);
    }
    fprintf(stderr,"graphs=%lld orientations=%lld strong=%lld unsat=%lld unknown=%lld nodes=%lld\n", graphs, cnt_orient, cnt_strong, cnt_bad, cnt_unknown, totalnodes);
}
