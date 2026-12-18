// Search 5-valent triangle-free Cayley graphs on semidirect products Z_m x|_u Z_k
// (elements (i,j): i in Z_m, j in Z_k; (i1,j1)(i2,j2) = (i1 + u^j1 * i2, j1+j2), u^k = 1 mod m)
// Output graphs that pass a quick heuristic 4-coloring failure for SAT check.
#include <bits/stdc++.h>
using namespace std;
int m,k,u; vector<int> upow;
int N;
inline int mul(int a,int b){int i1=a/k,j1=a%k,i2=b/k,j2=b%k; int i=(i1+ (long long)upow[j1]*i2)%m; int j=(j1+j2)%k; return i*k+j;}
vector<int> inv_;
mt19937 rng(12345);
// heuristic 4-coloring: DSATUR with randomized restarts + tabu (simple)
bool tabucol(const vector<vector<int>>&adj,int q,int iters){
  int n=adj.size(); vector<int> c(n); for(int v=0;v<n;v++) c[v]=rng()%q;
  vector<vector<int>> gam(n,vector<int>(q,0));
  int conf=0;
  for(int v=0;v<n;v++) for(int w:adj[v]){ gam[v][c[w]]++; if(w>v && c[w]==c[v]) conf++; }
  vector<vector<int>> tabu(n,vector<int>(q,0));
  for(int it=0;it<iters && conf>0;it++){
    int best=INT_MAX,bv=-1,bc=-1,cnt=0;
    for(int v=0;v<n;v++){ if(gam[v][c[v]]==0) continue;
      for(int cc=0;cc<q;cc++){ if(cc==c[v]) continue; int d=gam[v][cc]-gam[v][c[v]];
        if(tabu[v][cc]>it && conf+d>0) continue;
        if(d<best){best=d;bv=v;bc=cc;cnt=1;} else if(d==best){cnt++; if(rng()%cnt==0){bv=v;bc=cc;}} } }
    if(bv<0) continue;
    int old=c[bv]; conf+=best; c[bv]=bc; tabu[bv][old]=it+10+rng()%10;
    for(int w:adj[bv]){gam[w][old]--; gam[w][bc]++;}
  }
  return conf==0;
}
int main(int argc,char**argv){
  int maxN=atoi(argv[1]); long long tested=0,hard=0;
  for(N=6;N<=maxN;N+=1){
   for(k=1;k<=N;k++){ if(N%k) continue; m=N/k;
    // u with u^k == 1 mod m, gcd(u,m)=1 ; take canonical u (smallest in its <u> class roughly)
    set<int> seenGroups;
    for(u=1;u<max(m,2);u++){ if(m>1 && __gcd(u,m)!=1) continue; if(m==1 && u!=1) continue;
      long long p=1; for(int t=0;t<k;t++) p=p*u%max(m,1); if(m>1 && p!=1%m) continue;
      upow.assign(k,1%max(m,1)); for(int t=1;t<k;t++) upow[t]=(long long)upow[t-1]*u%m;
      if(m==1) upow.assign(k,0);
      inv_.assign(N,-1);
      for(int a=0;a<N;a++) for(int b=0;b<N;b++) if(mul(a,b)==0){inv_[a]=b;break;}
      vector<int> invol, pairsrep;
      for(int a=1;a<N;a++){ if(inv_[a]==a) invol.push_back(a); else if(a<inv_[a]) pairsrep.push_back(a);}
      // connection sets: (#invol, #pairs) in {(1,2),(3,1),(5,0)}
      vector<vector<int>> sets;
      auto addset=[&](vector<int> S){ sets.push_back(S); };
      int I=invol.size(), P=pairsrep.size();
      // sample to limit: enumerate all if small, else random sample
      long long total = (long long)I*P*(P-1)/2 + (long long)I*(I-1)*(I-2)/6*P + (I>=5? (long long)I*(I-1)*(I-2)*(I-3)*(I-4)/120:0);
      int limit=4000;
      if(total<=limit){
        for(int x=0;x<I;x++) for(int y=0;y<P;y++) for(int z=y+1;z<P;z++) addset({invol[x],pairsrep[y],inv_[pairsrep[y]],pairsrep[z],inv_[pairsrep[z]]});
        for(int a=0;a<I;a++)for(int b=a+1;b<I;b++)for(int c=b+1;c<I;c++)for(int y=0;y<P;y++) addset({invol[a],invol[b],invol[c],pairsrep[y],inv_[pairsrep[y]]});
        for(int a=0;a<I;a++)for(int b=a+1;b<I;b++)for(int c=b+1;c<I;c++)for(int d=c+1;d<I;d++)for(int e=d+1;e<I;e++) addset({invol[a],invol[b],invol[c],invol[d],invol[e]});
      } else {
        for(int t=0;t<limit;t++){ int r=rng()%3; vector<int>S;
          if(r==0 && I>=1 && P>=2){int y=rng()%P,z=rng()%P; if(y==z) continue; S={invol[rng()%I],pairsrep[y],inv_[pairsrep[y]],pairsrep[z],inv_[pairsrep[z]]};}
          else if(r==1 && I>=3 && P>=1){ set<int> ss; while((int)ss.size()<3) ss.insert(invol[rng()%I]); int y=rng()%P; S.assign(ss.begin(),ss.end()); S.push_back(pairsrep[y]); S.push_back(inv_[pairsrep[y]]);}
          else if(r==2 && I>=5){ set<int> ss; while((int)ss.size()<5) ss.insert(invol[rng()%I]); S.assign(ss.begin(),ss.end());}
          else continue; addset(S);} }
      for(auto&S:sets){
        set<int> Sset(S.begin(),S.end()); if(Sset.size()!=5) continue;
        // triangle-free: no s1 s2 s3 = e with s_i in S, i.e. s1*s2 not in S
        bool tri=false; for(int a:S){ for(int b:S){ if(Sset.count(mul(a,b))) {tri=true;break;} } if(tri)break;}
        if(tri) continue;
        // connectivity: generate subgroup
        vector<char> seen(N,0); vector<int> st={0}; seen[0]=1; int cnt=1;
        while(!st.empty()){int x=st.back();st.pop_back(); for(int s:S){int y=mul(x,s); if(!seen[y]){seen[y]=1;cnt++;st.push_back(y);}}}
        if(cnt!=N) continue;
        vector<vector<int>> adj(N); for(int x=0;x<N;x++) for(int s:S) adj[x].push_back(mul(x,s));
        tested++;
        bool ok=false; for(int r=0;r<3 && !ok;r++) ok=tabucol(adj,4,20000+N*200);
        if(!ok){ hard++; printf("HARD N=%d m=%d k=%d u=%d S=",N,m,k,u); for(int s:S) printf("%d,",s); printf("\n"); fflush(stdout);
          FILE*f=fopen(("hard_"+to_string(N)+"_"+to_string(m)+"_"+to_string(k)+"_"+to_string(u)+"_"+to_string(hard)+".txt").c_str(),"w");
          for(int x=0;x<N;x++) for(int y:adj[x]) if(x<y) fprintf(f,"%d %d\n",x,y); fclose(f);}
      }
    }}
    if(N%10==0){fprintf(stderr,"N=%d tested=%lld hard=%lld\n",N,tested,hard);}
  }
  fprintf(stderr,"done tested=%lld hard=%lld\n",tested,hard);
}
