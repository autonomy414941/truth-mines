#include <vector>
#include <array>
#include <iostream>
#include <fstream>
#include <map>
using namespace std;
int A[361][361],M[361][361],neg[361];
int mod(int x){x%=19;return x<0?x+19:x;}
int inv(int x){for(int j=1;j<19;j++)if(mod(j*x)==1)return j;return 0;}
struct Term{int a,i,j,k;};
struct Data{int mask,K,n,G1,G2;vector<int>C,L0,L1;vector<Term> H2,Q2,H3;};
using U=array<int,12>;
int lin(const vector<int>&c,const U&x){int y=0;for(size_t i=0;i<c.size();i++)y=A[y][M[c[i]][x[i]]];return y;}
int pol(const vector<Term>&p,const U&x,bool third){int u=0;for(auto q:p){int y=M[x[q.i]][x[q.j]];if(third)y=M[y][x[q.k]];u=A[u][M[q.a][y]];}return u;}
int crossq(const vector<Term>&p,const U&x,const U&y){int u=0;for(auto q:p)u=A[u][M[q.a][A[M[x[q.i]][y[q.j]]][M[x[q.j]][y[q.i]]]]];return u;}
int main(int argc,char**argv){
 for(int x=0;x<361;x++){neg[x]=mod(-x%19)+19*mod(-x/19);for(int y=0;y<361;y++){A[x][y]=mod(x%19+y%19)+19*mod(x/19+y/19);M[x][y]=mod((x%19)*(y%19)-(x/19)*(y/19))+19*mod((x%19)*(y/19)+(x/19)*(y%19));}}
 ifstream f(argv[1]);map<int,Data> tab;int mask;
 while(f>>mask){Data d;d.mask=mask;f>>d.K>>d.n;
  for(auto p:{&d.C,&d.L0,&d.L1}){p->resize(d.n);for(int &x:*p)f>>x;}f>>d.G1>>d.G2;
  int h=0;for(auto p:{&d.H2,&d.Q2,&d.H3}){int n;f>>n;for(int j=0;j<n;j++){Term t;f>>t.a>>t.i>>t.j;t.k=0;if(h==2)f>>t.k;p->push_back(t);}h++;}
  tab[mask]=d;
 }
 long long total=0,kept=0;
 while(cin>>mask){
  int K,n;cin>>K>>n;U ks{},x{},delta{},ep{};
  for(int j=0;j<n;j++)cin>>ks[j];
  for(int j=0;j<n;j++)cin>>x[j];
  auto &d=tab.at(mask);const auto C=d.C,L0=d.L0,L1=d.L1;total++;
  int iD=inv(12*K),B=mod(d.G1+K),U0=lin(L0,x);
  for(int j=0;j<n;j++)delta[j]=M[mod(-iD)][M[x[j]][A[U0][M[B][x[j]]]]];
  int U1=A[lin(L0,delta)][pol(d.Q2,x,false)],U2=lin(L1,x);
  for(int j=0;j<n;j++){
   int v=U1;
   if(x[j]){
    v=A[v][M[mod(d.G1+13*K)][delta[j]]];
    v=A[v][M[U2][x[j]]];
    v=A[v][M[d.G2][M[x[j]][x[j]]]];
    int z=1;for(int h=0;h<10;h++)z=M[z][x[j]];
    v=A[v][M[mod(66*K)][M[z][M[delta[j]][delta[j]]]]];
   }
   ep[j]=M[mod(-iD)][M[x[j]][v]];
  }
  // Input passed H1 degrees 1 and 2; independently confirm the latter substitution.
  if(lin(C,x)!=0||A[lin(C,delta)][pol(d.H2,x,false)]!=0)return 4;
  if(A[A[lin(C,ep)][crossq(d.H2,x,delta)]][pol(d.H3,x,true)])continue;
  kept++;cout<<mask<<" "<<K<<" "<<n;
  for(int j=0;j<n;j++)cout<<" "<<ks[j];
  for(int j=0;j<n;j++)cout<<" "<<x[j];cout<<"\n";
 }
 cerr<<"cubic "<<total<<" "<<kept<<endl;
}

