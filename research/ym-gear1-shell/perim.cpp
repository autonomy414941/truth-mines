// Ordinary periodic Wilson model. Descriptive checks for thin contours and an electric average.
#include <cstdio>
#include <cmath>
#include <filesystem>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
#include <algorithm>
#include <iomanip>
using namespace std;
struct Q {
 double a,b,c,d;
 Q operator*(Q v)const{return {a*v.a-b*v.b-c*v.c-d*v.d,a*v.b+b*v.a+c*v.d-d*v.c,a*v.c+c*v.a+d*v.b-b*v.d,a*v.d+d*v.a+b*v.c-c*v.b};}
 Q operator~()const{return {a,-b,-c,-d};}
 Q operator*(double t)const{return {a*t,b*t,c*t,d*t};}
 Q operator+(Q v)const{return {a+v.a,b+v.b,c+v.c,d+v.d};}
 double norm()const{return sqrt(a*a+b*b+c*c+d*d);}
 Q unit()const{return *this*(1/norm());}
};
Q phase(double x){return {cos(x),sin(x),0,0};}
int runseed;
mt19937_64 gen;
normal_distribution<double> normal;
double u(){return generate_canonical<double,53>(gen);}
double z(){return normal(gen);}
bool su;
Q haar(){return su?Q{z(),z(),z(),z()}.unit():phase(2*M_PI*u());}
Q heat(double k){
 if(k<1){for(;;){Q q=haar();if(u()<exp(k*(q.a-1)))return q;}}
 if(!su){for(;;){double x=z()*M_PI/(2*sqrt(k));if(abs(x)<M_PI && u()<exp(k*(cos(x)-1+2*x*x/(M_PI*M_PI))))return phase(x);}}
 for(;;){
  double x=z(),y=z(),v=z(),s=x*x+y*y+v*v,t=s/(2*k);
  if(t>=2 || u()>sqrt(1-t/2))continue;
  double f=sqrt((2-t)/(2*k));
  return {1-t,x*f,y*f,v*f};
 }
}
struct Staple{int a,b,c;double w;};
#include <cassert>
#include <array>
#include <fstream>
#include <string>
#include <numeric>
template<int D>
void test(int n0,double b,int reps,int skip,int seed){
 gen.seed(seed); normal.reset();
 array<int,5> n{};n.fill(n0);
 int V=1; array<int,D> h{};
 for(int i=0;i<D;i++){h[i]=V;V*=n[i];}
 auto next=[&](int x,int i,int dir=1){
   return x+h[i]*(dir-((x/h[i]%n[i]+dir+n[i])/n[i]-1)*n[i]);
 };
 vector<Q> A(V*D,phase(0)); vector<array<Staple,2*D-2>> st(V*D);
 for(int x=0;x<V;x++)for(int i=0;i<D;i++){
  int k=0;
  for(int j=0;j<D;j++)if(i!=j){
   int y=next(x,j,-1);
   st[D*x+i][k++]={D*x+j,D*next(x,j)+i,D*next(x,i)+j,1};
   st[D*x+i][k++]={-1-D*y-j,D*y+i,-1-D*next(y,i)-j,1};
  }
 }
 auto staple=[&](int e){
  Q S{};
  for(auto p:st[e]){
   auto a=p.a<0?~A[-1-p.a]:A[p.a];
   auto c=p.c<0?A[-1-p.c]:~A[p.c];
   S=S+a*A[p.b]*c;
  }
  return S;
 };
 auto action=[&](){
  double E=0;
  for(int x=0;x<V;x++)for(int i=0;i<D;i++)for(int j=i+1;j<D;j++)
   E+=(A[D*x+i]*A[D*next(x,i)+j]*~A[D*next(x,j)+i]*~A[D*x+j]).a;
  return E;
 };
 for(auto &a:A)a=haar();
 for(int k=0;k<8;k++){
    int e=int(u()*V*D); Q w=staple(e);
    double c=action()-(A[e]*~w).a;
    A[e]=haar(); assert(abs(action()-(A[e]*~w).a-c)<1e-7);
 }
 for(auto &a:A)a=phase(0);
 auto line=[&](int x,int i,int r){
  Q p=phase(0);for(int j=0;j<r;j++){p=p*A[x*D+i];x=next(x,i);}
  return p;
 };
 auto rectangle=[&](int x,int i,int r,int j,int s){
  return line(x,i,r)*line(next(x,i,r),j,s)*~line(next(x,j,s),i,r)*~line(x,j,s);
 };
 auto scalar=[&](Q p){if(su)p.b=p.c=p.d=0;return p;};
 auto dist=[](Q x,Q y){return pow((x+y*(-1)).norm(),2);};
 for(int s=-skip;s<reps;s++){
  for(int k=0;k<3;k++)for(int e=0;e<V*D;e++){
   Q S=staple(e);double m=S.norm();Q a=m?S*(1/m):phase(0);
   A[e]=(k?(a*~A[e]*a):(heat(b*m)*a)).unit();
  }
  if(s<0)continue;
  vector<Q> obs(n0);double one=0,longx=0,sq=0,adj=0,mean2=0,meanstep=0;
  int count=0;
  // Average all translates of a closed x line in a time plane.
  for(int x=0;x<V;x+=n0){
    Q p=scalar(line(x,0,n0));
    int t=x/h[D-1];
    obs[t]=obs[t]+p;
    adj+=dist(p,scalar(line(next(x,D-1),0,n0)));count++;
  }
  for(int j=0;j<n0;j++)obs[j]=obs[j]*(double(n0)/count);
  for(int j=0;j<n0;j++){
    mean2+=pow(obs[j].norm(),2)/n0;
    meanstep+=dist(obs[j],obs[(j+1)%n0])/n0;
  }
  for(int k=0;k<384;k++){
   int x=int(u()*V);int m=n0/2;
   one+=1-rectangle(x,0,1,1,1).a;
   longx+=1-rectangle(x,0,m,1,1).a;
   sq+=1-rectangle(x,0,m,1,m).a;
  }
  cout<<(su?"SU2":"U1")<<" "<<D<<" "<<n0<<" "<<b<<" "<<seed<<" "<<s<<" "
      <<setprecision(12)<<one/384<<" "<<longx/384<<" "<<sq/384<<" "
      <<adj/count<<" "<<meanstep<<" "<<mean2<<"\n";
 }
 cout.flush();
}
int main(int argc,char**argv){
 if(argc!=6)return 1;
 int a=atoi(argv[1]),N=atoi(argv[2]),reps=atoi(argv[3]),skip=atoi(argv[4]),seed=atoi(argv[5]);
 if(a<0||a>2||N<4||N>12||N%2||reps<1||skip<0)return 2;
 su=a!=0;
 for(int b:{4,16,64}){
   int key=seed+10000*a+100*N+b;
   if(a==1)test<5>(N,b,reps,skip,key);else test<4>(N,b,reps,skip,key);
 }
}
