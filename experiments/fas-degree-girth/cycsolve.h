// Cycle-based exact solver: colour arcs with K colours so that every directed cycle contains all K colours.
// Requires the explicit list of all directed cycles (as arc index lists).
#include <bits/stdc++.h>
struct CycSolver {
    int m, K; std::vector<std::vector<int>> cyc; std::vector<std::vector<int>> arcCyc;
    std::vector<int> colr; long long nodes=0, nodelimit=LLONG_MAX;
    // per-depth state
    std::vector<std::vector<int>> pres, unas, dom;
    bool propagate(int d, int a, int c){
        auto& P=pres[d]; auto& U=unas[d]; auto& D=dom[d];
        colr[a]=c; D[a]=1<<c;
        std::vector<std::pair<int,int>> q; q.push_back({a,c});
        size_t h=0;
        while(h<q.size()){
            int x=q[h].first, cx=q[h].second; h++;
            for(int ci: arcCyc[x]){
                P[ci]|=1<<cx; U[ci]--;
            }
            for(int ci: arcCyc[x]){
                int missing = K-__builtin_popcount(P[ci]);
                if(missing>U[ci]) return false;
                if(missing==U[ci] && missing>0){
                    int allow = ((1<<K)-1) & ~P[ci];
                    for(int b: cyc[ci]) if(colr[b]<0){
                        int nd = D[b] & allow;
                        if(nd==0) return false;
                        if(nd!=D[b]){ D[b]=nd; if(__builtin_popcount(nd)==1){ int cb=__builtin_ctz(nd); colr[b]=cb; q.push_back({b,cb}); } }
                    }
                }
            }
        }
        return true;
    }
    bool dfs(int d){
        if(++nodes>nodelimit) throw 1;
        int best=-1, bc=100;
        for(int a=0;a<m;a++) if(colr[a]<0){ int pc=__builtin_popcount(dom[d][a]); if(pc<bc || (pc==bc && arcCyc[a].size()>arcCyc[best].size())){bc=pc;best=a;} }
        if(best<0) return true;
        int D0=dom[d][best];
        for(int c=0;c<K;c++) if(D0>>c&1){
            pres[d+1]=pres[d]; unas[d+1]=unas[d]; dom[d+1]=dom[d];
            std::vector<int> savec=colr;
            if(propagate(d+1,best,c) && dfs(d+1)) return true;
            colr=savec;
        }
        return false;
    }
    // returns 1 SAT, 0 UNSAT, -1 unknown
    int solve(){
        // NB: a repeated colour in a cycle is allowed in general (cycle longer than K); handle by slack check
        nodes=0; colr.assign(m,-1);
        pres.assign(m+2, std::vector<int>(cyc.size(),0)); unas.assign(m+2, std::vector<int>(cyc.size(),0)); dom.assign(m+2, std::vector<int>(m,(1<<K)-1));
        for(size_t i=0;i<cyc.size();i++){ unas[0][i]=cyc[i].size(); if((int)cyc[i].size()<K) return 0; }
        // symmetry: shortest cycle gets colours 0..len-1 when len==K
        int sh=-1; for(size_t i=0;i<cyc.size();i++) if(sh<0 || cyc[i].size()<cyc[sh].size()) sh=i;
        try{
            if(sh>=0 && (int)cyc[sh].size()==K){
                for(int j=0;j<K;j++){ int a=cyc[sh][j]; if(colr[a]>=0){ if(colr[a]!=j) return 0; continue; } if(!(dom[0][a]>>j&1)) return 0; if(!propagate(0,a,j)) return 0; }
            }
            return dfs(0)?1:0;
        } catch(int){ return -1; }
    }
};
