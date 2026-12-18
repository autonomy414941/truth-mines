// exact minimum feedback arc set by DP over vertex subsets (n <= 26). Input lines: n m u1 v1 ...
#include <bits/stdc++.h>
using namespace std;
int main(){
    int n,m;
    vector<uint8_t> f;
    while(scanf("%d %d",&n,&m)==2){
        vector<uint32_t> out(n,0);
        for(int i=0;i<m;i++){int u,v; if(scanf("%d %d",&u,&v)!=2) return 1; out[u]|=1u<<v;}
        f.assign(1u<<n, 255); f[0]=0;
        // f[S] = min backward arcs when S occupies the first |S| positions; adding v last: backward arcs = arcs from v to S
        for(uint32_t S=1; S<(1u<<n); S++){
            int best=255; uint32_t T=S;
            while(T){ int v=__builtin_ctz(T); T&=T-1; uint32_t R=S&~(1u<<v); int c=f[R]+__builtin_popcount(out[v]&R); if(c<best) best=c; }
            f[S]=best;
        }
        printf("%d\n", f[(1u<<n)-1]); fflush(stdout);
    }
}
