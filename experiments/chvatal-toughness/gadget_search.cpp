// Fast exhaustive chordal (or general) gadget search with cost upper bounds from Hamiltonian paths of H'.
#include <bits/stdc++.h>
using namespace std;
int n; uint32_t adj0[32], adj[32];
static void parse_g6(const char*s){ n = s[0]-63; memset(adj0,0,sizeof adj0); int idx=1,k=6,val=0;
  for(int j=1;j<n;j++) for(int i=0;i<j;i++){ if(k==6){ val=s[idx++]-63; k=0;} int b=(val>>(5-k))&1; k++; if(b){adj0[i]|=1u<<j; adj0[j]|=1u<<i;} } }
static vector<uint32_t> LD;
static int capcost(uint32_t A, int cap){ int N=1<<n; uint32_t full=N-1; LD.assign((size_t)cap*N,0); auto ec=[&](int v){return (A>>v&1)?0:1;};
  for(int v=0;v<n;v++){ int c0=ec(v); if(c0<cap) LD[(size_t)c0*N+(1u<<v)]|=1u<<v; } int best=cap;
  for(uint32_t mask=1; mask<(uint32_t)N; mask++) for(int c=0;c<cap;c++){ uint32_t E=LD[(size_t)c*N+mask]; if(!E) continue;
      if(mask==full){ int cl=(E&A)?0:1; best=min(best,c+cl); continue; }
      uint32_t ext=0, e=E; while(e){int v=__builtin_ctz(e); e&=e-1; ext|=adj[v];} ext&=~mask;
      while(ext){int u=__builtin_ctz(ext); ext&=ext-1; LD[(size_t)c*N+(mask|1u<<u)]|=1u<<u;}
      int cl=(E&A)?0:1; uint32_t rest=full&~mask; while(rest){int u=__builtin_ctz(rest); rest&=rest-1; int c2=c+cl+ec(u); if(c2<cap) LD[(size_t)c2*N+(mask|1u<<u)]|=1u<<u;} }
  return best; }
int main(int argc,char**argv){
  int maxA=atoi(argv[1]); double thr=atof(argv[2]); bool cliqueA = argc>3 && atoi(argv[3]); // cliqueA: chordal mode (A clique in H', remove A-edges)
  char buf[256]; long long cnt=0, cand=0, dp=0;
  vector<uint32_t> compflat; vector<int> compstart; vector<uint32_t> order; vector<uint32_t> R;
  while(fgets(buf,sizeof buf,stdin)){
    size_t L=strlen(buf); while(L&&(buf[L-1]=='\n'||buf[L-1]=='\r')) buf[--L]=0; if(!L) continue;
    parse_g6(buf); cnt++; int N=1<<n; uint32_t full=N-1;
    if(order.size()!=(size_t)N){ order.clear(); for(int p=0;p<=n;p++) for(uint32_t S=0;S<(uint32_t)N;S++) if(__builtin_popcount(S)==p) order.push_back(S); }
    compflat.clear(); compstart.assign(N+1,0);
    for(uint32_t S=0;S<(uint32_t)N;S++){ compstart[S]=compflat.size(); uint32_t mask=full&~S, rem=mask; while(rem){ uint32_t st=rem&(-rem), comp=st, fr=st; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; uint32_t nb=adj0[v]&mask&~comp; comp|=nb; fr|=nb;} compflat.push_back(comp); rem&=~comp; } }
    compstart[N]=compflat.size();
    // Hamiltonian path end tables of H' (adj0): hp[u] = ends of Ham paths starting at u
    uint32_t hp[32]; uint32_t ends=0;
    for(int u=0;u<n;u++){ R.assign(N,0); R[1u<<u]=1u<<u; for(uint32_t m=1;m<(uint32_t)N;m++){ uint32_t e=R[m]; if(!e) continue; uint32_t ext=0; while(e){int v=__builtin_ctz(e); e&=e-1; ext|=adj0[v];} ext&=~m; while(ext){int w=__builtin_ctz(ext); ext&=ext-1; R[m|1u<<w]|=1u<<w;} } hp[u]=R[full]; if(hp[u]) ends|=1u<<u; }
    bool traceable = ends!=0;
    int pcub=1000; // upper bound on cost for any A: min #ends over path covers of H' (A-edge removal only adds free ends)
    if(!traceable){ for(int v=0;v<n;v++) adj[v]=adj0[v]; for(int cap=4; cap<=2*n+2; cap+=2){ int c=capcost(0,cap); if(c<cap){ pcub=c; break; } } }
    // candidate A sets
    vector<uint32_t> As;
    if(cliqueA){ function<void(uint32_t,uint32_t,int)> rec=[&](uint32_t cur, uint32_t cand, int sz){ if(sz>=1) As.push_back(cur); if(sz==maxA) return; while(cand){ int v=__builtin_ctz(cand); cand&=cand-1; rec(cur|1u<<v, cand&adj0[v]&~((1u<<(v+1))-1), sz+1);} }; rec(0,full,0); }
    else { function<void(uint32_t,uint32_t,int)> rec=[&](uint32_t cur, uint32_t cand, int sz){ if(sz>=1) As.push_back(cur); if(sz==maxA) return; while(cand){ int v=__builtin_ctz(cand); cand&=cand-1; rec(cur|1u<<v, cand&~adj0[v]&~((1u<<(v+1))-1), sz+1);} }; rec(0,full,0); }
    for(uint32_t A: As){
      // upper bound on cost c(H,A), H = H' - E(A)
      int cub = traceable?2:pcub;
      if(ends&A) cub=1;
      { uint32_t a=A; while(a){int u=__builtin_ctz(a); a&=a-1; if(hp[u]&A&~(1u<<u)){cub=0;break;}} }
      if(cub==0) continue;
      // early-reject scan with c=cub (if cub large use exact check later)
      double cb = cub>=1000 ? 1e9 : cub/2.0;
      bool rej=false; int f[34]; for(int k=0;k<34;k++) f[k]=1000;
      for(uint32_t S: order){ int w=0; for(int i=compstart[S];i<compstart[S+1];i++) if(!(compflat[i]&A)) w++; if(!w) continue; int s=__builtin_popcount(S); for(int k=w;k>=1&&f[k]>s;k--) f[k]=s; if(cb+s <= thr*w + 1e-12){ rej=true; break; } }
      if(rej) continue;
      cand++;
      if(cub>=1000){ // finish f (scan may have broken early? no: rej=false means full scan done)
      }
      int cneed=-1; for(int c=1;c<=2*n+1;c++){ double t=1e9; for(int k=1;k<=n;k++) if(f[k]<1000) t=min(t,(c/2.0+f[k])/k); if(t>thr+1e-12){cneed=c;break;} }
      if(cneed<0 || cneed>cub) continue;
      for(int v=0;v<n;v++) adj[v]=adj0[v]&~((A>>v&1)?A:0u);
      dp++; int c=capcost(A, cneed); if(c<cneed) continue; c=capcost(A,2*n+1);
      double t=1e9; int kb=0; for(int k=1;k<=n;k++) if(f[k]<1000){ double v=(c/2.0+f[k])/k; if(v<t){t=v;kb=k;} }
      if(c>=1 && t>thr+1e-12){ printf("%s A=%x c=%d tau_inf=%.6f kb=%d f=", buf, A, c, t, kb); for(int k=1;k<=n && f[k]<1000;k++) printf("%d,",f[k]); printf("\n"); fflush(stdout);} 
    }
  }
  fprintf(stderr,"graphs=%lld cand=%lld dp=%lld\n",cnt,cand,dp);
}
