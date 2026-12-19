#include <vector>
#include <array>
#include <iostream>
#include <unordered_map>
#include <map>
using namespace std;
int p(int n){n%=19;return n<0?n+19:n;}
int A[361][361],M[361][361],N[361];
using U=array<int,12>;
struct Node{U u{};int a=0,b=0;};
vector<int> roots;
int n,k[12],alpha[12],beta[12],gamma[12];
void go(int i,int end,int first,Node z,vector<Node>&X){
 if(i==end){X.push_back(z);return;}
 for(int x:roots){
  if(i<first&&x)continue;if(i==first&&x!=1)continue;
  Node y=z;y.u[i]=x;y.a=A[z.a][M[alpha[i]][x]];y.b=A[z.b][M[gamma[i]][x]];
  go(i+1,end,first,y,X);
 }
}
int main(){
 for(int i=0;i<361;i++){N[i]=p(-i%19)+19*p(-i/19);for(int j=0;j<361;j++){A[i][j]=p(i%19+j%19)+19*p(i/19+j/19);M[i][j]=p((i%19)*(j%19)-(i/19)*(j/19))+19*p((i%19)*(j/19)+(i/19)*(j%19));}}
 for(int i=0;i<361;i++){int x=1;for(int j=0;j<12;j++)x=M[x][i];if(!i||x==1)roots.push_back(i);}
 int s;while(cin>>s>>n){
  for(int i=0;i<n;i++)cin>>k[i];for(int i=0;i<n;i++)cin>>alpha[i];for(int i=0;i<n;i++)cin>>beta[i];for(int i=0;i<n;i++)cin>>gamma[i];
  int total[2]{};
  for(int f=0;f<n;f++){
   int mid=(n+f+1)/2;vector<Node>L,R;
   go(0,mid,f,{},L);go(mid,n,f,{},R);unordered_map<int,vector<U>>T;for(const auto&z:R)T[361*z.a+z.b].push_back(z.u);
   for(const auto&z:L){
    auto it=T.find(361*N[z.a]+N[z.b]);if(it==T.end())continue;
    for(const U&r:it->second){
     U x=z.u;for(int i=mid;i<n;i++)x[i]=r[i];
     U y=x;for(int i=0;i<n;i++)y[i]=x[i]%19+19*p(-x[i]/19);
     if(y<x)continue;
     int B=0;for(int i=0;i<n;i++)B=A[B][M[beta[i]][x[i]]];
     total[!!B]++;
     cout<<s<<" "<<B<<" "<<n;for(int i=0;i<n;i++)cout<<" "<<k[i];for(int i=0;i<n;i++)cout<<" "<<x[i];cout<<"\n";
    }
   }
  }
  cerr<<s<<" "<<total[0]<<" "<<total[1]<<endl;
 }
}

