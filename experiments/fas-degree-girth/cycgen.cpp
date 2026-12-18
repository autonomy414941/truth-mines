#include "cycsolve.h"
using namespace std;
int main(int argc,char**argv){
    long long lim = argc>1? atoll(argv[1]) : LLONG_MAX;
    int K,n,m;
    while(scanf("%d %d %d",&K,&n,&m)==3){
        vector<int> au(m),av(m); for(int i=0;i<m;i++) if(scanf("%d %d",&au[i],&av[i])!=2) return 1;
        CycSolver S; S.m=m; S.K=K; S.nodelimit=lim; S.arcCyc.assign(m,{});
        vector<vector<pair<int,int>>> adj(n); for(int j=0;j<m;j++) adj[au[j]].push_back({av[j],j});
        vector<int> path, onp(n,0);
        function<void(int,int)> go=[&](int s,int x){ for(auto [y,j]: adj[x]){ if(y==s){path.push_back(j);S.cyc.push_back(path);path.pop_back();} else if(y>s&&!onp[y]){onp[y]=1;path.push_back(j);go(s,y);path.pop_back();onp[y]=0;} } };
        for(int s=0;s<n;s++){onp[s]=1;go(s,s);onp[s]=0;}
        for(size_t i=0;i<S.cyc.size();i++) for(int j:S.cyc[i]) S.arcCyc[j].push_back(i);
        int r=S.solve();
        printf("%s cycles=%zu nodes=%lld", r==1?"SAT":r==0?"UNSAT":"UNKNOWN", S.cyc.size(), S.nodes);
        if(r==1){ printf(" col"); for(int i=0;i<m;i++) printf(" %d",S.colr[i]); }
        printf("\n"); fflush(stdout);
    }
}
