#include "interval.hpp"
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <iomanip>
struct Pt { int a,b; I x,y,w,m,gx,gy; };
long long q(Pt x){return 3LL*x.a*x.a+3LL*x.b*x.b-2LL*x.a*x.b;}
int main(int argc,char**argv){
 int n=argc>1?std::atoi(argv[1]):3;
 assert(1<=n&&n<=97);
 I h=I(33)/I(100),base=exp_small(sq(h)/I(48));
 int M=100*n*n;
 std::vector<I> e(2*M+1);e[M]=1;
 I inv=I(1)/base;
 for(int i=1;i<=M;i++){e[M+i]=e[M+i-1]*base;e[M-i]=e[M-i+1]*inv;}
 auto E=[&](int i){assert(std::abs(i)<=M);return e[M+i];};
 std::vector<Pt> p;
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++)
   p.push_back({2*i+1,2*j+1,h*I(2*i+1)/I(2),h*I(2*j+1)/I(2),i==j?sq(h)/I(2):sq(h),0,0,0});
 auto terms=[&](Pt x,Pt y){
   int a=-8*x.a*y.a,b=-8*x.a*y.b,c=-8*x.b*y.a,d=-8*x.b*y.b;
   return std::array<I,6>{E(a+d),E(b+c),E(a),E(d),E(b),E(c)};
 };
 for(auto &x:p){
   I ax=0,ay=0;
   for(auto y:p){
     auto v=terms(x,y);
     I wt=E(-q(y)+2*(x.a+x.b)*(y.a+y.b))*y.w;
     I u=I(2)*(v[0]+v[1])+v[2]+v[3]+v[4]+v[5];
     I s=(y.x+y.y)/I(6), k=I(2)/I(3);
     x.m=x.m+wt*u;
     ax=ax+wt*(u*s-k*(I(2)*(y.x*v[0]+y.y*v[1])+y.x*v[2]+y.y*v[4]));
     ay=ay+wt*(u*s-k*(I(2)*(y.y*v[0]+y.x*v[1])+y.y*v[3]+y.x*v[5]));
   }
   x.gx=ax/x.m; x.gy=ay/x.m;
 }
 const int wg[6]={48,48,24,24,24,24},sg[6]={2,-2,-2,-2,2,2},dv[6]={2,-2,1,1,-1,-1};
 constexpr int P=4096, N=13*P;
 std::vector<I> stab(N+1);
 for(int i=0;i<=N;i++)stab[i]=sinhc(I(static_cast<long double>(i)/P));
 auto fast_sinhc=[&](I x){
   long double al=(x.lo<=0&&x.hi>=0)?0:std::min(std::abs(x.lo),std::abs(x.hi));
   long double ah=std::max(std::abs(x.lo),std::abs(x.hi));
   assert(ah<13);
   int i=static_cast<int>(al*P),j=static_cast<int>(ah*P)+1;
   return I(stab[i].lo,stab[j].hi);
 };
 I total=0,trS=0,tr2=0;
 for(auto x:p)for(auto y:p){
   auto v=terms(x,y);
   I mult=E(-q(x)-q(y)+4*(x.a+x.b)*(y.a+y.b))*x.w*y.w/(x.m*y.m);
   I ux=(x.y/I(3)-x.x)/I(4)+(y.x+y.y)/I(6)-x.gx/I(2);
   I vx=(x.x/I(3)-x.y)/I(4)+(y.x+y.y)/I(6)-x.gy/I(2);
   I uy=(y.y/I(3)-y.x)/I(4)+(x.x+x.y)/I(6)-y.gx/I(2);
   I vy=(y.x/I(3)-y.y)/I(4)+(x.x+x.y)/I(6)-y.gy/I(2);
   I xc=I(2)*x.x/I(3),xd=I(2)*x.y/I(3),yc=I(2)*y.x/I(3),yd=I(2)*y.y/I(3);
   std::array<std::array<I,4>,6> slopes{{
     {ux-yc,vx-yd,uy-xc,vy-xd},{ux-yd,vx-yc,uy-xd,vy-xc},
     {ux-yc,vx,uy-xc,vy},{ux,vx-yd,uy,vy-xd},
     {ux-yd,vx,uy,vy-xc},{ux,vx-yc,uy-xd,vy}
   }};
   I tu=0,ss=0,dd=0;
   for(int i=0;i<6;i++)for(int j=i;j<6;j++){
     I vprod=v[i]*v[j];
     for(int k=0;k<4;k++)vprod=vprod*fast_sinhc((slopes[i][k]+slopes[j][k])*h/I(2));
     if(i==j)tu=tu+I(wg[i])*vprod;
     I f=(i==j?I(1):I(2))*vprod;
     ss=ss+I(sg[i]*sg[j])*f;
     dd=dd+I(2*dv[i]*dv[j])*f;
   }
   total=total+mult*tu;trS=trS+mult*ss;tr2=tr2+mult*dd;
 }
 I elastic=exp_small(sq(h)/I(3));
 total=total*elastic*elastic;
 trS=trS*elastic;tr2=tr2*elastic;
 std::cout<<std::setprecision(20)<<"n="<<n<<" trace-hi "<<total.hi<<" sign-hi "<<trS.hi<<" dim2-hi "<<tr2.hi<<"\n";
 if(n==97){
   if(!(total.hi<(I(89)/I(10)).lo && trS.hi<(I(67)/I(100)).lo && tr2.hi<(I(14)/I(10)).lo))return 1;
   std::cout<<"All three finite-box gates certified\n";
 }
}
