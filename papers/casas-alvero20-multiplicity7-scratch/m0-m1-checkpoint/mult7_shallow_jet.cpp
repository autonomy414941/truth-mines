#include <vector>
#include <array>
#include <iostream>
#include <cstdint>
#include <map>
#include <algorithm>
using namespace std;
constexpr int MAX=10;
using Jet=array<int,MAX+1>;
int A[361][361],M[361][361],N[361],Bin[21][21],A0[21],L;
int p(int x){x%=19;return x<0?x+19:x;}
int inv(int x){for(int i=1;i<19;i++)if(p(i*x)==1)return i;return 0;}
Jet one(){Jet V{};V[0]=1;return V;}
Jet mul(const Jet&a,const Jet&b){
 Jet c{};for(int i=0;i<=L;i++)if(a[i])for(int j=0;j<=L-i;j++)if(b[j])c[i+j]=A[c[i+j]][M[a[i]][b[j]]];
 return c;
}
void addjet(Jet&x,const Jet&y,int k=1){
 if(k)for(int i=0;i<=L;i++)if(y[i])x[i]=A[x[i]][M[k][y[i]]];
}
struct Row {int mask,K,n;array<int,12> ks,rs;};
int run(const Row&row,int end){
 array<int,21> W;W.fill(-2);for(int k=2;k<7;k++)W[k]=-1;
 vector<Jet> roots;
 for(int j=0;j<row.n;j++){
  int k=row.ks[j],r=row.rs[j];
  if(!r){W[k]=-1;continue;}
  auto i=find_if(roots.begin(),roots.end(),[&](const Jet &x){return x[0]==r;});
  if(i==roots.end()){Jet t{};t[0]=r;roots.push_back(t);W[k]=roots.size()-1;}
  else W[k]=i-roots.begin();
 }
 const int d=roots.size();vector<array<Jet,21>> powers(d);
 for(int j=0;j<=end;j++){
  L=j;array<Jet,21>B{};
  for(int i=0;i<d;i++){
   Jet Y=one();for(int h=1;h<=L;h++)Y[h]=roots[i][h-1];
   powers[i][0]=one();
   for(int h=1;h<=18;h++)powers[i][h]=mul(powers[i][h-1],Y);
  }
  for(int k=18;k>=2;k--){
   int w=W[k];if(w==-2)continue;
   if(w==-1){B[k][0]=A0[k];for(int l=k+1;l<=18;l++)addjet(B[k],B[l],p(-Bin[l][k]));}
   else {
    addjet(B[k],powers[w][20-k],A0[k]);
    for(int l=k+1;l<=18;l++)if(W[l]!=-2)addjet(B[k],mul(B[l],powers[w][l-k]),p(-Bin[l][k]));
   }
  }
  int h=(j==0)?1:0;
  for(int i=2;i<=18;i++)h=A[h][M[p(i-1)][B[i][j]]];
  if(h)return j;
  if(j==0||j==end)continue;
  vector<int> eps(d);
  array<Jet,MAX+1> G{};
  for(int i=0;i<=j;i++){int k=i+7;G[i][0]=p(Bin[20][k]/19);for(int l=k;l<=18;l++)addjet(G[i],B[l],p(Bin[l][k]));}
  for(int r=0;r<d;r++){
   array<Jet,14>P{};P[0]=one();for(int i=1;i<=13;i++)P[i]=mul(P[i-1],roots[r]);
   int b=A[M[row.K][P[12][j]]][M[row.K][P[13][j-1]]];
   for(int i=0;i<=j;i++)for(int h=0;h<=j-i;h++)if(G[i][h])b=A[b][M[G[i][h]][P[i][j-i-h]]];
   eps[r]=M[p(-inv(12*row.K))][M[roots[r][0]][b]];
  }
  for(int r=0;r<d;r++)roots[r][j]=eps[r];
 }
 return -1;
}
int main(int argc,char**argv){
 const int limit=argc>1?stoi(argv[1]):7;if(limit>MAX)return 2;
 for(int x=0;x<361;x++){N[x]=p(-x%19)+19*p(-x/19);for(int y=0;y<361;y++){A[x][y]=p(x%19+y%19)+19*p(x/19+y/19);M[x][y]=p((x%19)*(y%19)-(x/19)*(y/19))+19*p((x%19)*(y/19)+(x/19)*(y%19));}}
 for(int n=0;n<=20;n++){Bin[n][0]=Bin[n][n]=1;for(int k=1;k<n;k++)Bin[n][k]=Bin[n-1][k-1]+Bin[n-1][k];}
 for(int k=2;k<=18;k++)A0[k]=p(-Bin[20][k]/19);
 Row r;map<int,long long>C;
 while(cin>>r.mask>>r.K>>r.n){
  for(int k=0;k<r.n;k++)cin>>r.ks[k];
  for(int k=0;k<r.n;k++)cin>>r.rs[k];
  int j=run(r,limit);if(j>=0&&j<=3){cerr<<"input verification failed "<<r.mask<<" at "<<j<<endl;return 3;}
  C[j]++;
  if(j<0){
   cout<<r.mask<<" "<<r.K<<" "<<r.n;for(int i=0;i<r.n;i++)cout<<" "<<r.ks[i];for(int i=0;i<r.n;i++)cout<<" "<<r.rs[i];cout<<"\n";
  }
 }
 for(auto q:C)cerr<<q.first<<" "<<q.second<<endl;
}

