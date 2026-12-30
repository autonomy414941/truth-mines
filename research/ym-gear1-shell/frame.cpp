// Ordinary Wilson weights. Finite sample diagnostics of the reflection inequality.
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
void test(double b,int reps,int skip,int seed){
 gen.seed(seed); normal.reset();
 array<int,5> n{16,8,8,4,3};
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
 auto fan=[&](int x){
   Q phi{},line{};
   for(int j=2;j<=3;j++)for(int y=0;y<=1;y++)for(int z=0;z<=1;z++){
    int t=x;Q q=phase(0);
    auto step=[&](int i,int s=1){
      if(s<0)t=next(t,i,-1);
      q=q*(s<0?~A[t*D+i]:A[t*D+i]);
      if(s>0)t=next(t,i);
    };
    for(int i=0;i<j;i++)step(0);
    if(y)step(1);
    if(z)step(2);
    for(int i=j;i<8-j;i++)step(0);
    if(z)step(2,-1);
    if(y)step(1,-1);
    for(int i=0;i<j;i++)step(0);
    assert(t==next(x,0,8));
    if(!y&&!z)line=q;
    phi=phi+q*.125;
   }
   double h=phi.norm();
   double a=M_PI*.5*clamp((h-.50)/.25,0.,1.);
   return array<Q,3>{h?phi*(sin(a)/h):Q{},line*cos(a),line};
 };
 array<double,6> tot{};
 int samples=0;
 for(int s=-skip;s<reps;s++){
   for(int k=0;k<3;k++)for(int e=0;e<V*D;e++){
    Q S=staple(e);
    double m=S.norm(); Q a=m?S*(1/m):phase(0);
    A[e]=(k?(a*~A[e]*a):(heat(b*m)*a)).unit();
   }
   if(s<0)continue;
   for(int i=0;i<96;i++){
     int x=int(u()*V),y=next(x,0,8);
     auto X=fan(x),Y=fan(y),U=fan(next(x,3)),W=fan(next(y,3));
     auto h=A[x*D+3],g=A[y*D+3];
     double e=0,f=0,v=0,vt=0;
     for(int j=0;j<2;j++){
       double a=(X[j]+(h*U[j]*~g)*(-1)).norm();e+=a*a;
       for(int k=0;k<2;k++){
         Q q=X[j]*Y[k];double t=(q+(h*U[j]*W[k]*~h)*(-1)).norm();
         f+=t*t; v+=q.a*q.a; vt+=pow(q.a-(U[j]*W[k]).a,2);
       }
     }
     double l=(X[2]+(h*U[2]*~g)*(-1)).norm();
     array<double,6> obs{e,f,v,vt,l*l,X[1].norm()*X[1].norm()};
     for(size_t k=0;k<obs.size();k++)tot[k]+=obs[k];
     samples++;
   }
 }
 cout<<(su?"SU2":"U1")<<" "<<D<<" "<<b<<" "<<seed;
 for(double a:tot)cout<<" "<<setprecision(9)<<a/samples;
 cout<<endl;
}
int main(int argc,char **argv){
 if(argc!=4)return 1;
 int a=atoi(argv[1]),reps=atoi(argv[2]),skip=atoi(argv[3]);
 assert(0<=a&&a<=2&&reps>0&&skip>=0);
 su=a!=0;
 for(double b:{4.,16.,64.}){
  int seed=982107+int(b)+1000*a;
  if(a==1)test<5>(b,reps,skip,seed);else test<4>(b,reps,skip,seed);
 }
}
