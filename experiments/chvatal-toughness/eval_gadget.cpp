// evaluate gadget given as edge list on stdin: n, then A mask, then edges
#include <bits/stdc++.h>
using namespace std;
int n; uint32_t adj[32]; uint32_t Amask;
int main(){ int m; cin>>n>>Amask>>m; for(int i=0;i<m;i++){int a,b;cin>>a>>b; adj[a]|=1u<<b; adj[b]|=1u<<a;}
  int N=1<<n; uint32_t full=N-1; int fk[40]; for(int k=0;k<40;k++) fk[k]=1000; vector<uint32_t> bestS(40,0);
  for(uint32_t S=0;S<(uint32_t)N;S++){ uint32_t mask=full&~S, rem=mask; int w=0; while(rem){ uint32_t st=rem&(-rem), comp=st, fr=st; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; uint32_t nb=adj[v]&mask&~comp; comp|=nb; fr|=nb;} if(!(comp&Amask)) w++; rem&=~comp;} int s=__builtin_popcount(S); for(int k=w;k>=1&&fk[k]>s;k--){ fk[k]=s; bestS[k]=S;} }
  // cost via layered DP up to cap 8
  int cap=8; vector<uint32_t> LD((size_t)cap*N,0); uint32_t A=Amask; auto ec=[&](int v){return (A>>v&1)?0:1;};
  for(int v=0;v<n;v++){ int c0=ec(v); if(c0<cap) LD[(size_t)c0*N+(1u<<v)]|=1u<<v; } int best=cap;
  for(uint32_t mask=1; mask<(uint32_t)N; mask++) for(int c=0;c<cap;c++){ uint32_t E=LD[(size_t)c*N+mask]; if(!E) continue;
      if(mask==full){ int cl=(E&A)?0:1; best=min(best,c+cl); continue; }
      uint32_t ext=0, e=E; while(e){int v=__builtin_ctz(e); e&=e-1; ext|=adj[v];} ext&=~mask;
      while(ext){int u=__builtin_ctz(ext); ext&=ext-1; LD[(size_t)c*N+(mask|1u<<u)]|=1u<<u;}
      int cl=(E&A)?0:1; uint32_t rest=full&~mask; while(rest){int u=__builtin_ctz(rest); rest&=rest-1; int c2=c+cl+ec(u); if(c2<cap) LD[(size_t)c2*N+(mask|1u<<u)]|=1u<<u;} }
  int c=best; double t=1e9; int kb=0; for(int k=1;k<40;k++) if(fk[k]<1000){ double v=(c/2.0+fk[k])/k; if(v<t){t=v;kb=k;} }
  printf("n=%d c=%d tau_inf=%.6f kb=%d f=",n,c,t,kb); for(int k=1;k<40&&fk[k]<1000;k++) printf("%d,",fk[k]); printf(" S*=%x\n",bestS[kb]);
}
