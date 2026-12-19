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
#include <sstream>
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
void handle(int j,int j2,int j3,const F& y,const F& z,const vector<int>& mod){
 F o(1);if(y.zero()||z.zero())return;
 vector<F> V(7);V[j]=o;V[j2]=y;V[j3]=z;
 vector<F> q(6);q[5]=F(15);
 for(int i=4;i>=1;i--)for(int k=i+1;k<=5;k++)acc(q[i],mul(q[k],fp(V[i],k-i)),-Cn(7+k,7+i));
 if(!q[1].zero())return;F K;for(int k=1;k<=5;k++)acc(K,q[k],-1);if(K.zero())return;
 acc(q[0],K,-1);for(int i=1;i<=5;i++)acc(q[0],q[i],-1);assert(q[0].zero());
 auto Q=[&](const F&x){F z=mul(K,fp(x,12));for(int k=0;k<6;k++)add(z,mul(q[k],fp(x,k)));return z;};
 assert(Q(y).zero()&&Q(z).zero()&&Q(o).zero());
 P p,b,g;
 auto U=[&](const F&r){F u;acc(u,V[4],7);acc(u,r,13);return u;};
 evalpoly(p,13,[&](const F&x){return mul(x,Q(x));});
 evalpoly(b,13,[&](const F&x){F u=U(x);return mul(u,Q(u));});
 fq_nmod_poly_gcd(g.v,p.v,b.v,Kbase);
 roots(g,[&](int k,const F&r,auto f){
  if(k!=1){cout<<"REXT "<<(100*j+10*j2+j3)<<" "<<mod.size()-1<<" "<<k<<endl;return;}
  V[5]=U(r);V[6]=r;cout<<"CASE "<<(100*j+10*j2+j3)<<" "<<mod.size()-1;for(auto x:mod)cout<<" "<<x;for(auto x:V)out(x);out(K);out(q[0]);cout<<endl;
 });
}

using T3=array<int,3>;
void run(int j,int k,int l,const vector<int>& m,const array<vector<T3>,3>& T){
 F y;fq_nmod_gen(y.x,Kbase);if(m.size()==2)y=F(-m[0]);if(y.zero())return;
 P p,q,g;for(int it=0;it<2;it++)for(auto w:T[it]){P& f=it?q:p;F v;fq_nmod_poly_get_coeff(v.x,f.v,w[0],Kbase);acc(v,fp(y,w[1]),w[2]);f.s(w[0],v);}
 fq_nmod_poly_gcd(g.v,p.v,q.v,Kbase);
 if(j==1){P third;for(auto w:T[2]){F v;fq_nmod_poly_get_coeff(v.x,third.v,w[0],Kbase);acc(v,fp(y,w[1]),w[2]);third.s(w[0],v);}fq_nmod_poly_gcd(g.v,g.v,third.v,Kbase);}
 roots(g,[&](int d,const F&z,auto f){if(d!=1){cout<<"ZEXT "<<j<<" "<<k<<" "<<m.size()-1<<" "<<d;out(y);F a;for(int i=0;i<=d;i++){fq_nmod_poly_get_coeff(a.x,f,i,Kbase);out(a);}cout<<endl;return;}handle(j,k,l,y,z,m);});
}
int main(){
 ifstream in("m5-2207-ainner-three.log");string s;
 vector<vector<int>> mods;array<vector<T3>,3> T;int j=0,k=0,l=0,it=0;
 while(in>>s){
  if(s=="MODE"){in>>j>>k>>l;getline(in,s);mods.clear();T={};it=0;}
  else if(s=="FACTOR"){int n;in>>n;vector<int> f(n+1);for(auto& x:f)in>>x;mods.push_back(f);}
  else if(s=="TERMS"){int n;in>>n;for(int i=0;i<n;i++){T3 z;in>>z[0]>>z[1]>>z[2];T[it].push_back(z);}if(++it==(j==1?3:2)){
    for(auto m:mods){
     int n=m.size()-1;nmod_poly_t a;nmod_poly_init(a,19);for(int j=0;j<=n;j++)nmod_poly_set_coeff_ui(a,j,m[j]);
     fq_nmod_ctx_init_modulus(Kbase,a,"v");run(j,k,l,m,T);fq_nmod_ctx_clear(Kbase);nmod_poly_clear(a);
    }
   }}else return 3;
 }
}
