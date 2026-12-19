#include <vector>
#include <array>
#include <iostream>
#include <algorithm>
#include <cstdint>
using namespace std;
int A[361][361],M[361][361],neg[361];
int mod(int n){n%=19;return n<0?n+19:n;}
struct Data {int mask,K,n;int k[12],c[12],q[12][12];};
using U=array<int,12>;
struct Node {U x{};int l=0,q=0;};
vector<int> roots;
long long totalv=0,kept=0;
int evq(const Data&d,const U&x,int lo,int hi){
 int r=0;
 for(int i=lo;i<hi;i++)if(x[i])for(int j=i;j<hi;j++)if(x[j]&&d.q[i][j])
  r=A[r][M[d.q[i][j]][M[x[i]][x[j]]]];
 return r;
}
void enumv(const Data&d,int lo,int hi,Node u,vector<Node>&v,int first){
 if(lo==hi){v.push_back(u);return;}
 for(int x:roots){
  if(lo<first&&x)continue;
  if(lo==first&&x!=1)continue;
  u.x[lo]=x;Node w=u;w.l=A[u.l][M[d.c[lo]][x]];
  enumv(d,lo+1,hi,w,v,first);
 }
}
int main(){
 for(int x=0;x<361;x++){neg[x]=mod(-x%19)+19*mod(-x/19);for(int y=0;y<361;y++){
  A[x][y]=mod(x%19+y%19)+19*mod(x/19+y/19);
  M[x][y]=mod((x%19)*(y%19)-(x/19)*(y/19))+19*mod((x%19)*(y/19)+(x/19)*(y%19));
 }}
 for(int x=0;x<361;x++){int n=1;for(int i=0;i<12;i++)n=M[n][x];if(!x||n==1)roots.push_back(x);}
 if(roots.size()!=13)return 2;
 int cases;cin>>cases;
 for(int j=0;j<cases;j++){
  Data d;cin>>d.mask>>d.K>>d.n;for(int i=0;i<d.n;i++)cin>>d.k[i];for(int i=0;i<d.n;i++)cin>>d.c[i];for(int i=0;i<d.n;i++)for(int t=0;t<d.n;t++)cin>>d.q[i][t];
  for(int first=0;first<d.n;first++){
   int mid=(d.n+first+1)/2;
   vector<Node>L,R;enumv(d,0,mid,{},L,first);enumv(d,mid,d.n,{},R,first);
   array<vector<Node>,361> v;
   for(auto r:R){r.q=evq(d,r.x,mid,d.n);v[r.l].push_back(r);}
   for(const Node& l:L){
    int q0=evq(d,l.x,0,mid);
    int cross[12]{};
    for(int j=mid;j<d.n;j++)for(int i=0;i<mid;i++)cross[j]=A[cross[j]][M[d.q[i][j]][l.x[i]]];
    for(const Node&r:v[neg[l.l]]){
     totalv++;
     int z=A[q0][r.q];for(int i=mid;i<d.n;i++)z=A[z][M[cross[i]][r.x[i]]];
     if(z)continue;
     // The degree-two base field conjugation gives no new residue chart.
     U x=l.x;for(int i=mid;i<d.n;i++)x[i]=r.x[i];
     U y=x;for(int i=0;i<d.n;i++)y[i]=x[i]%19+19*mod(-x[i]/19);
     if(y<x)continue;
     kept++;cout<<d.mask<<" "<<d.K<<" "<<d.n;
     for(int i=0;i<d.n;i++)cout<<" "<<d.k[i];
     for(int i=0;i<d.n;i++)cout<<" "<<x[i];cout<<"\n";
    }
   }
  }
  cerr<<d.mask<<" "<<totalv<<" "<<kept<<endl;
 }
}

