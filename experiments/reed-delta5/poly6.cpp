// Random t-circulant triangle-free graphs with all degrees in {4,5}; test 4-colorability by tabucol, dump failures.
int DMAX=6, NMAX=90;
#include <bits/stdc++.h>
using namespace std;
mt19937_64 rng;
bool tabucol(const vector<vector<int>>&adj,int q,long iters){
  int n=adj.size(); vector<int> c(n); for(int v=0;v<n;v++) c[v]=rng()%q;
  vector<vector<int>> gam(n,vector<int>(q,0)); int conf=0;
  for(int v=0;v<n;v++) for(int w:adj[v]){ gam[v][c[w]]++; if(w>v && c[w]==c[v]) conf++; }
  vector<vector<long>> tabu(n,vector<long>(q,0));
  for(long it=0;it<iters && conf>0;it++){
    int best=INT_MAX,bv=-1,bc=-1,cnt=0;
    for(int v=0;v<n;v++){ if(gam[v][c[v]]==0) continue;
      for(int cc=0;cc<q;cc++){ if(cc==c[v]) continue; int d=gam[v][cc]-gam[v][c[v]];
        if(tabu[v][cc]>it && conf+d>0) continue;
        if(d<best){best=d;bv=v;bc=cc;cnt=1;} else if(d==best){cnt++; if(rng()%cnt==0){bv=v;bc=cc;}} } }
    if(bv<0) continue;
    int old=c[bv]; conf+=best; c[bv]=bc; tabu[bv][old]=it+7+rng()%10;
    for(int w:adj[bv]){gam[w][old]--; gam[w][bc]++;}
  }
  return conf==0;
}
int main(int argc,char**argv){
  int seed=atoi(argv[1]); long samples=atol(argv[2]); rng.seed(seed); if(argc>3) DMAX=atoi(argv[3]); if(argc>4) NMAX=atoi(argv[4]);
  long tested=0,hard=0;
  for(long s=0;s<samples;s++){
    int t=2+rng()%4; int m=5+rng()%(NMAX/t-4); int n=t*m;
    // choose per orbit degrees and random connection sets
    vector<set<pair<int,int>>> E; // edge set as pairs of vertex ids
    set<pair<int,int>> edges; vector<int> deg(n,0);
    auto vid=[&](int orb,int x){return orb*m+((x%m)+m)%m;};
    // random orbit-level edges: pick (i,j,d) and add all m (or m/2 for involutory) edges if keeps deg<=5 and triangle-free
    vector<vector<int>> adj(n);
    auto has=[&](int a,int b){return edges.count({min(a,b),max(a,b)})>0;};
    int attempts=0;
    while(attempts<200){
      attempts++;
      int i=rng()%t,j=rng()%t,d=rng()%m;
      if(i==j && d==0) continue;
      vector<pair<int,int>> add;
      for(int x=0;x<m;x++){int a=vid(i,x),b=vid(j,x+d); if(a==b) {add.clear();break;} if(!has(a,b)) add.push_back({min(a,b),max(a,b)});}
      if(add.empty()) continue;
      sort(add.begin(),add.end()); add.erase(unique(add.begin(),add.end()),add.end());
      vector<int> dd(n,0); for(auto&e:add){dd[e.first]++;dd[e.second]++;}
      bool ok=true; for(int v=0;v<n;v++) if(deg[v]+dd[v]>DMAX){ok=false;break;}
      if(!ok) continue;
      // triangle check: tentatively add
      for(auto&e:add){adj[e.first].push_back(e.second);adj[e.second].push_back(e.first);}
      bool tri=false;
      for(auto&e:add){ // common neighbor
        vector<char> mark(n,0); for(int w:adj[e.first]) mark[w]=1; for(int w:adj[e.second]) if(mark[w]){tri=true;break;} if(tri)break;}
      if(tri){ for(auto&e:add){adj[e.first].pop_back();adj[e.second].pop_back();} continue; }
      for(auto&e:add){edges.insert(e);deg[e.first]++;deg[e.second]++;}
    }
    int mn=*min_element(deg.begin(),deg.end()); if(mn<4) continue;
    tested++;
    bool ok=false; for(int r=0;r<3&&!ok;r++) ok=tabucol(adj,4,20000+n*500);
    if(!ok){hard++; char fn[100]; sprintf(fn,"phard_%d_%ld.txt",seed,hard); FILE*f=fopen(fn,"w"); for(auto&e:edges) fprintf(f,"%d %d\n",e.first,e.second); fclose(f); printf("HARD t=%d m=%d n=%d\n",t,m,n); fflush(stdout);}
    if(s%200000==0){fprintf(stderr,"seed %d s=%ld tested=%ld hard=%ld\n",seed,s,tested,hard);}
  }
  fprintf(stderr,"done seed %d tested=%ld hard=%ld\n",seed,tested,hard);
}
