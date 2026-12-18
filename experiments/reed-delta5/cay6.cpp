// Random D-valent triangle-free Cayley graphs on Z_m x|_u Z_k; report those tabucol cannot q-colour.
#include <bits/stdc++.h>
using namespace std;
int m,k,u; vector<int> upow; int N;
inline int mul(int a,int b){int i1=a/k,j1=a%k,i2=b/k,j2=b%k; int i=(i1+(long long)upow[j1]*i2)%m; int j=(j1+j2)%k; return i*k+j;}
vector<int> inv_; mt19937 rng(777);
bool tabucol(const vector<vector<int>>&adj,int q,int iters){
  int n=adj.size(); vector<int> c(n); for(int v=0;v<n;v++) c[v]=rng()%q;
  vector<vector<int>> gam(n,vector<int>(q,0)); int conf=0;
  for(int v=0;v<n;v++) for(int w:adj[v]){ gam[v][c[w]]++; if(w>v&&c[w]==c[v]) conf++; }
  vector<vector<int>> tabu(n,vector<int>(q,0));
  for(int it=0;it<iters&&conf>0;it++){
    int best=INT_MAX,bv=-1,bc=-1,cnt=0;
    for(int v=0;v<n;v++){ if(gam[v][c[v]]==0) continue;
      for(int cc=0;cc<q;cc++){ if(cc==c[v]) continue; int d=gam[v][cc]-gam[v][c[v]];
        if(tabu[v][cc]>it&&conf+d>0) continue;
        if(d<best){best=d;bv=v;bc=cc;cnt=1;} else if(d==best){cnt++; if(rng()%cnt==0){bv=v;bc=cc;}} } }
    if(bv<0) continue; int old=c[bv]; conf+=best; c[bv]=bc; tabu[bv][old]=it+10+rng()%10;
    for(int w:adj[bv]){gam[w][old]--; gam[w][bc]++;}
  }
  return conf==0;
}
int main(int argc,char**argv){
  int minN=atoi(argv[1]),maxN=atoi(argv[2]),D=atoi(argv[3]),Q=atoi(argv[4]),limit=atoi(argv[5]);
  long long tested=0,hard=0; set<vector<int>> dummy;
  for(N=minN;N<=maxN;N++){
   for(k=1;k<=N;k++){ if(N%k) continue; m=N/k;
    for(u=1;u<max(m,2);u++){ if(m>1&&__gcd(u,m)!=1) continue; if(m==1&&u!=1) continue;
      long long p=1; for(int t=0;t<k;t++) p=p*u%max(m,1); if(m>1&&p!=1%m) continue;
      upow.assign(k,1%max(m,1)); for(int t=1;t<k;t++) upow[t]=(long long)upow[t-1]*u%m; if(m==1) upow.assign(k,0);
      inv_.assign(N,-1); for(int a=0;a<N;a++) for(int b=0;b<N;b++) if(mul(a,b)==0){inv_[a]=b;break;}
      set<vector<int>> seenS;
      for(int t=0;t<limit;t++){
        set<int> S; int guard=0;
        while((int)S.size()<D && guard<50){ guard++; int a=1+rng()%(N-1); if(S.count(a)) continue;
          int need=(inv_[a]==a)?1:2; if((int)S.size()+need>D) continue; S.insert(a); S.insert(inv_[a]); }
        if((int)S.size()!=D) continue;
        vector<int> Sv(S.begin(),S.end()); if(!seenS.insert(Sv).second) continue;
        bool tri=false; for(int a:Sv){ for(int b:Sv) if(S.count(mul(a,b))){tri=true;break;} if(tri)break;} if(tri) continue;
        vector<char> seen(N,0); vector<int> st={0}; seen[0]=1; int cnt=1;
        while(!st.empty()){int x=st.back();st.pop_back(); for(int s:Sv){int y=mul(x,s); if(!seen[y]){seen[y]=1;cnt++;st.push_back(y);}}}
        if(cnt!=N) continue;
        vector<vector<int>> adj(N); for(int x=0;x<N;x++) for(int s:Sv) adj[x].push_back(mul(x,s));
        tested++; bool ok=false; for(int r=0;r<3&&!ok;r++) ok=tabucol(adj,Q,20000+N*300);
        if(!ok){ hard++; printf("HARD N=%d m=%d k=%d u=%d S=",N,m,k,u); for(int s:Sv) printf("%d,",s); printf("\n"); fflush(stdout);
          FILE*f=fopen(("h6_"+to_string(N)+"_"+to_string(m)+"_"+to_string(k)+"_"+to_string(u)+"_"+to_string(hard)+".txt").c_str(),"w");
          for(int x=0;x<N;x++) for(int y:adj[x]) if(x<y) fprintf(f,"%d %d\n",x,y); fclose(f);}
      }
    }}
    fprintf(stderr,"N=%d tested=%lld hard=%lld\n",N,tested,hard);
  }
  fprintf(stderr,"done tested=%lld hard=%lld\n",tested,hard);
}
