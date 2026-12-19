#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mpoly.h>
#include <iostream>
#include <string>
using namespace std;
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <vector>
#include <flint/fq_nmod_mpoly.h>
#include <cassert>
fq_nmod_ctx_t Kbase;
int p(int x){x%=19;return x<0?x+19:x;}
struct F {
 fq_nmod_t x;
 F(){fq_nmod_init(x,Kbase);}
 explicit F(int n):F(){fq_nmod_set_ui(x,p(n),Kbase);}
 F(const F &y):F(){fq_nmod_set(x,y.x,Kbase);}
 F(F&&y):F(){fq_nmod_swap(x,y.x,Kbase);}
 ~F(){fq_nmod_clear(x,Kbase);}
 F& operator=(const F& a){if(this!=&a)fq_nmod_set(x,a.x,Kbase);return *this;}
 F& operator=(F&& a){if(this!=&a)fq_nmod_swap(x,a.x,Kbase);return *this;}
 bool zero()const{return fq_nmod_is_zero(x,Kbase);}
 bool operator==(const F& b)const{return fq_nmod_equal(x,b.x,Kbase);}
};
F mul(const F&a,const F&b){F r;if(!a.zero()&&!b.zero())fq_nmod_mul(r.x,a.x,b.x,Kbase);return r;}
F inv(const F&a){F r;fq_nmod_inv(r.x,a.x,Kbase);return r;}
F fp(const F&a,int k){F r;fq_nmod_pow_ui(r.x,a.x,k,Kbase);return r;}
void add(F&a,const F&b){if(!b.zero())fq_nmod_add(a.x,a.x,b.x,Kbase);}
void acc(F&a,const F&b,int n){if(p(n)&&!b.zero()){F t;fq_nmod_mul_ui(t.x,b.x,p(n),Kbase);add(a,t);}}
F sub(const F&a,const F&b){F c=a;acc(c,b,-1);return c;}
#include <array>
#include <fstream>
vector<array<int,3>> TERMS[3][2];
vector<vector<int>> FACTORS[3];
F delta(const F&x,int n){F a(1),y;for(int i=0;i<n;i++){add(y,a);a=mul(a,x);}return y;}
F A0(const F&x){F y(1);acc(y,delta(x,12),7);return y;}
struct P { fq_nmod_poly_t v; P(){fq_nmod_poly_init(v,Kbase);} ~P(){fq_nmod_poly_clear(v,Kbase);} void s(int i,const F&a){fq_nmod_poly_set_coeff(v,i,a.x,Kbase);} };
F B0(const F&x){F y=delta(x,2);acc(y,delta(x,12),16);return y;}
void roots(P& p, const auto& f){
 if(fq_nmod_poly_is_zero(p.v,Kbase)){cout<<"ZERO POLY\n";return;}
 fq_nmod_poly_factor_t L;fq_nmod_poly_factor_init(L,Kbase);F l;fq_nmod_poly_factor(L,l.x,p.v,Kbase);
 for(int i=0;i<L->num;i++){int d=fq_nmod_poly_degree(L->poly+i,Kbase);F x;fq_nmod_poly_get_coeff(x.x,L->poly+i,0,Kbase);acc(x,x,-2);f(d,x,L->poly+i);}
 fq_nmod_poly_factor_clear(L,Kbase);
}
void evalpoly(P& p,int n,const auto& fn){ // only nonzero-degree <19, Vandermonde interpolation
 for(int i=0;i<=n;i++){
  F y=fn(F(i));vector<F> a(n+1);a[0]=F(1);int d=0;F den(1);
  for(int j=0;j<=n;j++)if(j!=i){for(int k=++d;k>=0;k--){F z;if(k)z=a[k-1];acc(z,a[k],-j);a[k]=z;}den=mul(den,F(i-j));}
  F s=mul(y,inv(den));for(int k=0;k<=n;k++){F z;fq_nmod_poly_get_coeff(z.x,p.v,k,Kbase);add(z,mul(s,a[k]));p.s(k,z);}
 }
}
void out(const F& a){int n=fq_nmod_ctx_degree(Kbase);for(int i=0;i<n;i++)cout<<" "<<nmod_poly_get_coeff_ui(a.x,i);}
void go(int mode,const F&t,const vector<int>& mod){
 F o(1),d=(mode==1?o:t),e=(mode==2?o:t);
 F q3;acc(q3,fp(d,2),8);acc(q3,mul(d,e),3);F q4;acc(q4,e,-2);
 F Kc(192);acc(Kc,q3,5);acc(Kc,q4,6);
 auto C=[&](const F&x){F a=mul(Kc,delta(x,12));acc(a,delta(x,5),16);add(a,mul(q4,delta(x,4)));add(a,mul(q3,delta(x,3)));return a;};
 assert(A0(t).zero()&&!B0(t).zero());F q2;acc(q2,mul(C(t),inv(B0(t))),-1);
 auto Rest=[&](const F&x){F a=C(x);add(a,mul(q2,B0(x)));return a;};
 auto Q2=[&](const F&x){F a;acc(a,fp(x,3),-5);acc(a,mul(e,fp(x,2)),-4);acc(a,mul(x,fp(d,2)),-4);acc(a,mul(mul(x,d),e),8);return a;};
 auto Q1=[&](const F&x){F a;acc(a,fp(x,4),3);acc(a,mul(e,fp(x,3)),7);add(a,mul(sub(fp(d,2),mul(F(2),mul(d,e))),fp(x,2)));acc(a,mul(x,q2),10);return a;};
 P bb,cc;evalpoly(bb,16,[&](const F&x){F a=Rest(x);add(a,mul(A0(x),Q1(x)));return mul(sub(x,o),a);});evalpoly(cc,3,[&](const F&x){return sub(Q2(x),q2);});
 roots(cc,[&](int k,const F& c,auto poly){
  if(k!=1){cout<<"CEXT "<<mode<<" "<<mod.size()-1<<" "<<k<<endl;return;}
  if(c.zero())return;
  P eq,g;evalpoly(eq,4,[&](const F& x){if(c==o)return F();F a=Rest(c);add(a,mul(A0(c),Q1(x)));return a;});
  fq_nmod_poly_gcd(g.v,bb.v,eq.v,Kbase);
  roots(g,[&](int l,const F&b,auto poly2){
   if(l!=1){cout<<"BEXT "<<mode<<" "<<mod.size()-1<<" "<<l<<endl;return;}
   if(b.zero())return;F q1=Q1(b),K=Kc;acc(K,q2,16);acc(K,q1,7);if(K.zero())return;F q0(-16);for(auto v:{q1,q2,q3,q4,K})acc(q0,v,-1);
   F u=d;F reflected;acc(reflected,e,2);acc(reflected,d,-1);
   auto Q=[&](const F&x){F a=q0;add(a,mul(q1,x));add(a,mul(q2,fp(x,2)));add(a,mul(q3,fp(x,3)));add(a,mul(q4,fp(x,4)));acc(a,fp(x,5),16);add(a,mul(K,fp(x,12)));return a;};
   for(const auto& U:{u,reflected}){if(!Q(U).zero()&&!U.zero())continue;cout<<"CASE "<<mod.size()-1<<" "<<q0.zero();for(int i:mod)cout<<" "<<i;for(auto v:{b,c,d,e,U,K,q0})out(v);cout<<endl;}
  });
 });
}
int Cn(int n,int k){int v=1;for(int i=0;i<k;i++)v=v*(n-i)/(i+1);return v;}
void handle(const F&d,const F&e,const vector<int>& m){
 F o(1);
 vector<F> q(7);q[6]=F(-1);vector<F> W={F(),F(),F(),d,e,o};
 for(int j=5;j>=3;j--)for(int k=j+1;k<=6;k++)acc(q[j],mul(q[k],fp(W[j],k-j)),-Cn(7+k,7+j));
 for(int k=3;k<=6;k++)acc(q[2],q[k],-2*(12-k));
 F K;for(int k=2;k<=6;k++)acc(K,q[k],-1);if(K.zero())return;
 auto Q=[&](const F&x){F z=mul(K,fp(x,12));for(int k=2;k<=6;k++)add(z,mul(q[k],fp(x,k)));return z;};
 auto V=[&](const F&x){F z=q[2];for(int k=3;k<=6;k++)acc(z,mul(q[k],fp(x,k-2)),Cn(7+k,9));return z;};
 auto B=[&](const F&x){F z;for(int k=2;k<=6;k++)acc(z,mul(q[k],fp(x,k-1)),Cn(7+k,8));return z;};
 assert(Q(d).zero()&&Q(e).zero()&&Q(o).zero());
 P cc,bb,ee,g,gg;evalpoly(cc,4,V);evalpoly(bb,5,B);evalpoly(ee,12,Q);fq_nmod_poly_gcd(g.v,cc.v,ee.v,Kbase);fq_nmod_poly_gcd(gg.v,bb.v,ee.v,Kbase);
 roots(g,[&](int h,const F&c,auto f){
  if(h!=1){cout<<"CEXT "<<m.size()-1<<" "<<h<<endl;return;}
  roots(gg,[&](int h,const F&b,auto f){
   if(h!=1){cout<<"BEXT "<<m.size()-1<<" "<<h<<endl;return;}
   if(b.zero()&&!q[2].zero())return; // inner weighted quadratic obstruction
   cout<<"CASE "<<m.size()-1;for(int j:m)cout<<" "<<j;
   for(auto x:{b,c,d,e,K})out(x);for(auto x:q)out(x);cout<<endl;
  });
 });
}
int main(){
 ifstream in("m6-575-repeat-ainner.log");string l;
 getline(in,l);
 vector<pair<int,vector<int>>> mods;array<vector<array<int,3>>,2>T;int i=0;
 while(in>>l){
  if(l=="factor"){int j,n;in>>j>>n;vector<int> m(n+1);for(auto& x:m)in>>x;mods.push_back({j,m});}
  else if(l=="unit"){getline(in,l);}
  else if(l=="terms"){int n;in>>n;for(int k=0;k<n;k++){array<int,3>a;in>>a[0]>>a[1]>>a[2];T[i].push_back(a);}i++;}
  else return 3;
 }
 mods.push_back({5,{0,1}});mods.push_back({6,{0,1}});mods.push_back({7,{0,1}});mods.push_back({8,{0,1}});
 for(auto [j,m]:mods){
  int n=m.size()-1;nmod_poly_t f;nmod_poly_init(f,19);for(int i=0;i<=n;i++)nmod_poly_set_coeff_ui(f,i,m[i]);
  fq_nmod_ctx_init_modulus(Kbase,f,"u");
  {
   F x;fq_nmod_gen(x.x,Kbase);if(n==1)x=F(-m[0]);
   if(j==5)handle(F(1),F(1),m);if(j==6)handle(F(),F(),m);if(j==7)handle(F(),F(1),m);if(j==8)handle(F(1),F(),m);if(j==3)handle(F(),x,m);if(j==4)handle(x,F(),m);
   if(j==1)handle(x,F(1),m);
   if(j==0)handle(F(1),x,m);
   if(j==2&&!x.zero()&&!(x==F(1))){
    P p,q,g;for(int k=0;k<2;k++)for(auto a:T[k]){P& f=k?q:p;F y;fq_nmod_poly_get_coeff(y.x,f.v,a[0],Kbase);acc(y,fp(x,a[1]),a[2]);f.s(a[0],y);}
    fq_nmod_poly_gcd(g.v,p.v,q.v,Kbase);
    roots(g,[&](int d,const F&e,auto f){if(d!=1){cout<<"EEXT "<<n<<" "<<d<<endl;return;}if(!(e==F(1))&&!e.zero())handle(x,e,m);});
   }
  }fq_nmod_ctx_clear(Kbase);nmod_poly_clear(f);
 }
}
