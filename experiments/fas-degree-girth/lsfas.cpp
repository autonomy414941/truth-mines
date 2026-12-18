// Local search for orgraphs with max total degree <= D, directed girth >= G, maximizing R*fas - arcs.
// Reports any orgraph with R*fas > arcs (i.e. fas/arcs > 1/R).
#include <bits/stdc++.h>
using namespace std;
int n, D, G, R; mt19937_64 rng;
vector<uint8_t> f;
int minfas(const vector<uint32_t>& out){
    for(uint32_t S=1; S<(1u<<n); S++){
        int best=255; uint32_t T=S;
        while(T){ int v=__builtin_ctz(T); T&=T-1; uint32_t Rr=S&~(1u<<v); int c=f[Rr]+__builtin_popcount(out[v]&Rr); if(c<best) best=c; }
        f[S]=best;
    }
    return f[(1u<<n)-1];
}
struct Gr { vector<uint32_t> out, in; int a=0; };
int deg(const Gr& g, int v){ return __builtin_popcount(g.out[v])+__builtin_popcount(g.in[v]); }
// shortest path length from s to t (<= lim), else lim+1
int dist(const Gr& g, int s, int t, int lim){
    if(s==t) return 0; uint32_t fr=1u<<s, seen=fr;
    for(int d=1; d<=lim; d++){ uint32_t nf=0; for(uint32_t T=fr;T;T&=T-1){ nf|=g.out[__builtin_ctz(T)]; } if(nf>>t&1) return d; nf&=~seen; if(!nf) return lim+1; seen|=nf; fr=nf; }
    return lim+1;
}
bool canadd(const Gr& g, int u, int v){
    if(u==v || (g.out[u]>>v&1) || (g.out[v]>>u&1)) return false;
    if(deg(g,u)>=D || deg(g,v)>=D) return false;
    return dist(g, v, u, G-2) > G-2;  // new cycles have length >= G
}
void add(Gr& g,int u,int v){ g.out[u]|=1u<<v; g.in[v]|=1u<<u; g.a++; }
void del(Gr& g,int u,int v){ g.out[u]&=~(1u<<v); g.in[v]&=~(1u<<u); g.a--; }
void saturate(Gr& g){
    vector<pair<int,int>> cand; for(int u=0;u<n;u++) for(int v=0;v<n;v++) if(u!=v) cand.push_back({u,v});
    shuffle(cand.begin(),cand.end(),rng);
    for(auto [u,v]: cand) if(canadd(g,u,v)) add(g,u,v);
}
int main(int argc,char**argv){
    n=atoi(argv[1]); D=atoi(argv[2]); G=atoi(argv[3]); R=atoi(argv[4]); long long iters=atoll(argv[5]); rng.seed(atoll(argv[6]));
    f.assign(1u<<n,0);
    Gr g; g.out.assign(n,0); g.in.assign(n,0); saturate(g);
    int fas=minfas(g.out); int score=R*fas-g.a; int best=score;
    double T=1.0;
    for(long long it=0; it<iters; it++){
        Gr h=g;
        // move: remove k random arcs (1..3), then saturate randomly
        int k=1+rng()%3;
        vector<pair<int,int>> arcs; for(int u=0;u<n;u++) for(uint32_t S=h.out[u];S;S&=S-1) arcs.push_back({u,__builtin_ctz(S)});
        for(int j=0;j<k && !arcs.empty();j++){ int i=rng()%arcs.size(); del(h,arcs[i].first,arcs[i].second); arcs.erase(arcs.begin()+i); }
        // optionally reverse one arc if allowed
        if(rng()%2 && !arcs.empty()){ int i=rng()%arcs.size(); auto [u,v]=arcs[i]; del(h,u,v); if(canadd(h,v,u)) add(h,v,u); else add(h,u,v); }
        saturate(h);
        int fh=minfas(h.out); int sh=R*fh-h.a;
        if(sh>=score || exp((sh-score)/T) > (rng()%1000000)/1e6){ g=h; score=sh; fas=fh; }
        T=max(0.05, T*0.9995);
        if(score>best){ best=score; fprintf(stderr,"it=%lld best=%d fas=%d a=%d\n",it,best,fas,g.a); }
        if(score>0){
            printf("FOUND n=%d D=%d G=%d fas=%d a=%d arcs:",n,D,G,fas,g.a);
            for(int u=0;u<n;u++) for(uint32_t S=g.out[u];S;S&=S-1) printf(" %d>%d",u,__builtin_ctz(S));
            printf("\n"); fflush(stdout); return 0;
        }
    }
    printf("none best=%d\n",best);
}
