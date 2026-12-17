#include <bits/stdc++.h>
using namespace std;
int n; uint32_t adj[32]; uint32_t Amask; mt19937_64 rng; bool chordalReq=false;
static int fk[40]; 
static void compute_f(){ int N=1<<n; uint32_t full=N-1; for(int k=0;k<40;k++) fk[k]=1000;
  for(uint32_t S=0;S<(uint32_t)N;S++){ uint32_t mask=full&~S, rem=mask; int w=0; while(rem){ uint32_t st=rem&(-rem), comp=st, fr=st; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; uint32_t nb=adj[v]&mask&~comp; comp|=nb; fr|=nb;} if(!(comp&Amask)) w++; rem&=~comp;} int s=__builtin_popcount(S); for(int k=w;k>=1&&fk[k]>s;k--) fk[k]=s; } }
static vector<uint32_t> LD;
static int capcost(int cap){ int N=1<<n; uint32_t full=N-1, A=Amask; LD.assign((size_t)cap*N,0); auto ec=[&](int v){return (A>>v&1)?0:1;};
  for(int v=0;v<n;v++){ int c0=ec(v); if(c0<cap) LD[(size_t)c0*N+(1u<<v)]|=1u<<v; } int best=cap;
  for(uint32_t mask=1; mask<(uint32_t)N; mask++) for(int c=0;c<cap;c++){ uint32_t E=LD[(size_t)c*N+mask]; if(!E) continue;
      if(mask==full){ int cl=(E&A)?0:1; best=min(best,c+cl); continue; }
      uint32_t ext=0, e=E; while(e){int v=__builtin_ctz(e); e&=e-1; ext|=adj[v];} ext&=~mask;
      while(ext){int u=__builtin_ctz(ext); ext&=ext-1; LD[(size_t)c*N+(mask|1u<<u)]|=1u<<u;}
      int cl=(E&A)?0:1; uint32_t rest=full&~mask; while(rest){int u=__builtin_ctz(rest); rest&=rest-1; int c2=c+cl+ec(u); if(c2<cap) LD[(size_t)c2*N+(mask|1u<<u)]|=1u<<u;} }
  return best; }
static bool isChordal(){ // MCS + PEO check, with A completed to clique
  uint32_t ad[32]; for(int v=0;v<n;v++) ad[v]=adj[v]|((Amask>>v&1)?(Amask&~(1u<<v)):0);
  vector<int> w(n,0), order; uint32_t used=0; for(int it=0;it<n;it++){ int b=-1; for(int v=0;v<n;v++) if(!(used>>v&1) && (b<0||w[v]>w[b])) b=v; used|=1u<<b; order.push_back(b); uint32_t nb=ad[b]&~used; while(nb){int u=__builtin_ctz(nb); nb&=nb-1; w[u]++;} }
  // order is reverse PEO; check: for each v, its earlier neighbors (in order) minus the latest one must be adjacent to the latest
  vector<int> pos(n); for(int i=0;i<n;i++) pos[order[i]]=i;
  for(int i=0;i<n;i++){ int v=order[i]; uint32_t earlier=0; uint32_t nb=ad[v]; int p=-1; while(nb){int u=__builtin_ctz(nb); nb&=nb-1; if(pos[u]<i){ earlier|=1u<<u; if(p<0||pos[u]>pos[p]) p=u; }} if(p>=0){ uint32_t rest=earlier&~(1u<<p); if((rest&ad[p])!=rest) return false; } }
  return true; }
struct Sc{ double t; int tight; int c; };
static bool conn(){ uint32_t full=(1u<<n)-1, comp=1, fr=1; uint32_t ad[32]; for(int v=0;v<n;v++) ad[v]=adj[v]|((Amask>>v&1)?Amask:0); while(fr){int v=__builtin_ctz(fr); fr&=fr-1; uint32_t nb=ad[v]&~comp; comp|=nb; fr|=nb;} return comp==full; }
static Sc score(){ Sc r{-1,0,0}; if(!conn()) return r; if(chordalReq && !isChordal()) return r; int c=capcost(6); if(c<1) return r; compute_f();
  double t=1e9; for(int k=1;k<40;k++) if(fk[k]<1000) t=min(t,(c/2.0+fk[k])/k);
  int tight=0; for(int k=1;k<40;k++) if(fk[k]<1000 && fabs((c/2.0+fk[k])/k - t)<1e-9) tight++;
  r.t=t; r.tight=tight; r.c=c; return r; }
static string g6(){ string s; s+=char(n+63); int k=0,val=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ val=(val<<1)|((adj[i]>>j)&1); if(++k==6){s+=char(val+63);k=0;val=0;} } if(k){ val<<=(6-k); s+=char(val+63);} return s; }
static double val(const Sc&s){ return s.t - 0.01*s.tight; }
int main(int argc,char**argv){
  n=atoi(argv[1]); int na=atoi(argv[2]); uint64_t seed=atoll(argv[3]); double secs=atof(argv[4]); chordalReq = argc>5 && atoi(argv[5]);
  double thr = chordalReq? 1.75 : 2.25;
  rng.seed(seed); Amask=(1u<<na)-1; auto t0=chrono::steady_clock::now(); double gbest=-1; long it=0;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    // random init until valid
    Sc cur; int tries=0;
    if(argc>7){ const char* s=argv[6]; int n0=s[0]-63; do { memset(adj,0,sizeof adj); int idx=1,k=6,v6=0; for(int j=1;j<n0;j++) for(int i=0;i<j;i++){ if(k==6){v6=s[idx++]-63;k=0;} int b=(v6>>(5-k))&1; k++; if(b){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
        Amask=(uint32_t)atoll(argv[7]); double p=0.15+0.35*(rng()%1000)/1000.0; for(int v=n0;v<n;v++) for(int u=0;u<v;u++) if((rng()%1000)<p*1000){adj[u]|=1u<<v; adj[v]|=1u<<u;}
        cur=score(); tries++; } while(cur.t<0 && tries<5000); }
    else
    do { memset(adj,0,sizeof adj); double p=0.2+0.4*(rng()%1000)/1000.0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ if((Amask>>i&1)&&(Amask>>j&1)) continue; if((rng()%1000)<p*1000){adj[i]|=1u<<j; adj[j]|=1u<<i;}} cur=score(); tries++; } while(cur.t<0 && tries<2000);
    if(cur.t<0) continue;
    double T=0.02;
    for(int step=0;step<20000;step++){ it++;
      int i=rng()%n, j=rng()%n; if(i==j) continue; if((Amask>>i&1)&&(Amask>>j&1)) continue;
      int i2=-1,j2=-1; if(rng()%3==0){ i2=rng()%n; j2=rng()%n; if(i2==j2||((Amask>>i2&1)&&(Amask>>j2&1))) i2=-1; }
      adj[i]^=1u<<j; adj[j]^=1u<<i; if(i2>=0){adj[i2]^=1u<<j2; adj[j2]^=1u<<i2;}
      Sc s=score();
      if(s.t>=0 && (val(s)>=val(cur) || exp((val(s)-val(cur))/T) > (rng()%1000000)/1e6)){ cur=s; if(cur.t>gbest){ gbest=cur.t; fprintf(stderr,"[%d] best %.6f c=%d tight=%d %s\n",(int)seed,gbest,cur.c,cur.tight,g6().c_str()); }
        if(cur.t>thr+1e-9){ printf("FOUND %.6f c=%d %s na=%d\n",cur.t,cur.c,g6().c_str(),na); fflush(stdout);} }
      else { adj[i]^=1u<<j; adj[j]^=1u<<i; if(i2>=0){adj[i2]^=1u<<j2; adj[j2]^=1u<<i2;} }
      T*=0.9997; if(T<0.002) T=0.002;
    }
  }
  fprintf(stderr,"[%d] done it=%ld best=%.6f\n",(int)seed,it,gbest);
}
