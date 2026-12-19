#include <array>
#include <vector>
#include <iostream>
#include <fstream>
#include <cstdint>
#include <unordered_map>
using namespace std;
using Key=array<unsigned char,40>;using U=array<unsigned char,12>;using V=array<int,20>;
struct Hash{size_t operator()(const Key&x)const{uint64_t z=0x517cc1b727220a95ULL;for(auto i:x)z=(z^(i+1))*0x9e3779b185ebca87ULL;return z;}};
int mod(int x){x%=19;return x<0?x+19:x;}
struct Data{int m,G,n;int ks[12],a[12],b[12];};
struct Node{Key q{};U v{};};
struct Solver {
 int d,mode,first;
 Data A;
 vector<V> roots;
 Key coeff[12][13]{};
 Key target{};
 vector<Node> left,right;
 void setup(){
  for(int i=0;i<A.n;i++)for(size_t j=0;j<roots.size();j++)for(int k=0;k<d;k++){
   coeff[i][j][k]=mod(A.a[i]*roots[j][k]);
   coeff[i][j][d+k]=mod(A.b[i]*roots[j][k]);
  }
  target[d]=0;
 }
 void enumv(int n,int mx,Node r,vector<Node>&out){
  if(n==mx){out.push_back(r);return;}
  for(size_t j=0;j<roots.size();j++){
   if(mode){if(n==0&&j!=1)continue;if(n==1&&j!=1)continue;if(n==2&&j!=0)continue;}
   else {if(n<first&&j!=0)continue;if(n==first&&j!=1)continue;}
   Node t=r;t.v[n]=j;
   for(int i=0;i<2*d;i++)t.q[i]=(r.q[i]+coeff[n][j][i])%19;
   enumv(n+1,mx,t,out);
  }
 }
 int go(){
  int mid=mode?(A.n+1)/2:(first+A.n+1)/2;int k=0;
  enumv(0,mid,{},left);enumv(mid,A.n,{},right);
  unordered_map<Key,vector<U>,Hash>M;
  for(auto &x:right)M[x.q].push_back(x.v);
  for(auto &x:left){Key h{};for(int i=0;i<2*d;i++)h[i]=mod(target[i]-x.q[i]);
   auto it=M.find(h);if(it==M.end())continue;
   for(auto& y:it->second){
    k++;cout<<A.m<<" "<<mode<<" "<<A.G<<" "<<A.n;
    for(int i=0;i<A.n;i++)cout<<" "<<A.ks[i];
    for(int i=0;i<A.n;i++)cout<<" "<<(int)(i<mid?x.v[i]:y[i]);
    cout<<"\n";
   }
  }
  return k;
 }
};
int main(int argc,char**argv){
 ifstream f(argv[1]);int d;f>>d;if(d!=4)return 2;int x;
 for(int i=0;i<=d;i++)f>>x;
 V Z{},O{};O[0]=1;
 vector<V> R[2];R[1]={Z,O};
 for(int i=0;i<11;i++){V U{};for(int j=0;j<d;j++)f>>U[j];if(U!=O)R[1].push_back(U);}
 R[0]={Z,O};for(int i=1;i<=9;i++){V U{};U[i]=1;R[0].push_back(U);}V V0{};for(int i=0;i<10;i++)V0[i]=18;R[0].push_back(V0);
 int cases;cin>>cases;long long counts[2]{};
 for(int z=0;z<cases;z++){
  Data W;cin>>W.m>>W.G>>W.n;for(int i=0;i<W.n;i++)cin>>W.ks[i];for(int i=0;i<W.n;i++)cin>>W.a[i];for(int i=0;i<W.n;i++)cin>>W.b[i];
  if(W.m==4071)continue;
  for(int c:{1}){
   for(int f=1;f<=W.n;f++){
    Solver S;S.A=W;S.d=4;S.mode=c;S.first=f;S.roots=R[c];S.setup();counts[c]+=S.go();if(c)break;
   }
  }
  cerr<<W.m<<" "<<counts[0]<<" "<<counts[1]<<endl;
 }
}
