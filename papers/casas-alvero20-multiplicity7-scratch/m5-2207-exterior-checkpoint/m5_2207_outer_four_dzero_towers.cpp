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
 F q3;acc(q3,fp(d,2),17);acc(q3,mul(d,e),4);F q4;acc(q4,e,10);
 F Kc(180);acc(Kc,q3,5);acc(Kc,q4,6);
 auto C=[&](const F&x){F a=mul(Kc,delta(x,12));acc(a,delta(x,5),15);add(a,mul(q4,delta(x,4)));add(a,mul(q3,delta(x,3)));return a;};
 assert(A0(t).zero()&&!B0(t).zero());F q2;acc(q2,mul(C(t),inv(B0(t))),-1);
 auto Rest=[&](const F&x){F a=C(x);add(a,mul(q2,B0(x)));return a;};
 auto Q2=[&](const F&x){F a;acc(a,fp(x,3),6);acc(a,mul(e,fp(x,2)),1);acc(a,mul(x,fp(d,2)),1);acc(a,mul(mul(x,d),e),17);return a;};
 auto Q1=[&](const F&x){F a;acc(a,fp(x,4),4);acc(a,mul(e,fp(x,3)),3);F s;acc(s,fp(d,2),14);acc(s,mul(d,e),10);add(a,mul(s,fp(x,2)));acc(a,mul(x,q2),10);return a;};
 P bb,cc;evalpoly(bb,16,[&](const F&x){F a=Rest(x);add(a,mul(A0(x),Q1(x)));return mul(sub(x,o),a);});evalpoly(cc,3,[&](const F&x){return sub(Q2(x),q2);});
 roots(cc,[&](int k,const F& c,auto poly){
  if(k!=1){cout<<"CEXT "<<mode<<" "<<mod.size()-1<<" "<<k<<endl;return;}
  if(c.zero())return;
  P eq,g;evalpoly(eq,4,[&](const F& x){if(c==o)return F();F a=Rest(c);add(a,mul(A0(c),Q1(x)));return a;});
  fq_nmod_poly_gcd(g.v,bb.v,eq.v,Kbase);
  roots(g,[&](int l,const F&b,auto poly2){
   if(l!=1){cout<<"BEXT "<<mode<<" "<<mod.size()-1<<" "<<l<<endl;return;}
   if(b.zero())return;F q1=Q1(b),K=Kc;acc(K,q2,16);acc(K,q1,7);if(K.zero())return;F q0(-15);for(auto v:{q1,q2,q3,q4,K})acc(q0,v,-1);
   F u=d;F reflected;acc(reflected,e,2);acc(reflected,d,-1);
   auto Q=[&](const F&x){F a=q0;add(a,mul(q1,x));add(a,mul(q2,fp(x,2)));add(a,mul(q3,fp(x,3)));add(a,mul(q4,fp(x,4)));acc(a,fp(x,5),16);add(a,mul(K,fp(x,12)));return a;};
   for(const auto& U:{u,reflected}){if(!Q(U).zero()&&!U.zero())continue;cout<<"CASE "<<mod.size()-1<<" "<<q0.zero();for(int i:mod)cout<<" "<<i;for(auto v:{b,c,d,e,U,K,q0})out(v);cout<<endl;}
  });
 });
}
void run(const F&d,const F&e,const vector<int>& mod){
 F o(1),t=A0(d).zero()?e:d;
 F q3;acc(q3,fp(d,2),17);acc(q3,mul(d,e),4);F q4;acc(q4,e,10);
 F Kc(180);acc(Kc,q3,5);acc(Kc,q4,6);
 auto C=[&](const F&x){F a=mul(Kc,delta(x,12));acc(a,delta(x,5),15);add(a,mul(q4,delta(x,4)));add(a,mul(q3,delta(x,3)));return a;};
 if(A0(t).zero()){cout<<"DOUBLEA "<<mod.size()-1<<endl;return;}
 auto Q2=[&](const F&x){F a;acc(a,fp(x,3),6);acc(a,mul(e,fp(x,2)),1);acc(a,mul(x,fp(d,2)),1);acc(a,mul(mul(x,d),e),17);return a;};
 auto W=[&](const F&c,const F&x){F q2=Q2(c),q1=C(t);add(q1,mul(B0(t),q2));q1=mul(q1,inv(A0(t)));acc(q1,q1,-2);
   F Q=C(x);add(Q,mul(A0(x),q1));add(Q,mul(B0(x),q2));return array<F,3>{q1,q2,Q};};
 P cc;evalpoly(cc,15,[&](const F&c){return mul(sub(c,o),W(c,c)[2]);});
 roots(cc,[&](int k,const F&c,auto z){
   if(k!=1){cout<<"CEXT "<<mod.size()-1<<" "<<k<<endl;return;}if(c.zero())return;
   auto V=W(c,t);F q1=V[0],q2=V[1];
   F K=Kc;acc(K,q1,7);acc(K,q2,16);if(K.zero())return;
   F q0(-15);for(auto v:{q1,q2,q3,q4,K})acc(q0,v,-1);
   auto Q1=[&](const F&x){F a;acc(a,fp(x,4),4);acc(a,mul(e,fp(x,3)),3);F s;acc(s,fp(d,2),14);acc(s,mul(d,e),10);add(a,mul(s,fp(x,2)));acc(a,mul(x,q2),10);return a;};
   P p,q,g;evalpoly(p,4,[&](const F&x){return sub(Q1(x),q1);});evalpoly(q,12,[&](const F&x){return mul(sub(x,o),W(c,x)[2]);});fq_nmod_poly_gcd(g.v,p.v,q.v,Kbase);
   roots(g,[&](int l,const F&b,auto h){
    if(l!=1){cout<<"BEXT "<<mod.size()-1<<" "<<l<<endl;return;}if(b.zero())return;
    P p2,q2p;auto Q=[&](const F& x){return mul(sub(x,o),W(c,x)[2]);};
    auto U=[&](const F& r){F u;acc(u,e,7);acc(u,r,13);return u;};
    evalpoly(p2,13,[&](const F&x){return mul(x,Q(x));});evalpoly(q2p,13,[&](const F&x){F u=U(x);return mul(u,Q(u));});
    fq_nmod_poly_gcd(p2.v,p2.v,q2p.v,Kbase);
    roots(p2,[&](int n,const F&r,auto f){
     if(n!=1){cout<<"REXT "<<mod.size()-1<<" "<<n<<endl;return;}
     cout<<"CASE 12345 "<<mod.size()-1;for(int i:mod)cout<<" "<<i;for(auto v:{o,b,c,d,e,U(r),r,K,q0})out(v);cout<<endl;
    });
   });
 });
}
int main(){
 ifstream in("m5-2207-outer-four-dzero-consistency.log");string s;int n;
 while(in>>s>>n){
  assert(s=="PAIR");vector<int> src(n+1),dd(n),ee(n);for(auto& x:src)in>>x;for(auto& x:dd)in>>x;for(auto& x:ee)in>>x;
  vector<int> L;
  if(n==1)L={12};if(n==3)L={6};if(n==8)L={12,7};if(n==19)L={10};
  for(int l:L){
   fmpz_t pp;fmpz_init_set_ui(pp,19);fq_nmod_ctx_init(Kbase,pp,n*l,"v");fmpz_clear(pp);
   {
    vector<int> mod(n*l+1);auto f=fq_nmod_ctx_modulus(Kbase);for(int i=0;i<=n*l;i++)mod[i]=nmod_poly_get_coeff_ui(f,i);
    P poly;for(int i=0;i<=n;i++)poly.s(i,F(src[i]));
    bool keep=true;
    roots(poly,[&](int z,const F&t,auto g){
     assert(z==1);if(!keep)return;keep=false;
     auto ev=[&](auto& v){F a;for(int i=n-1;i>=0;i--){a=mul(a,t);add(a,F(v[i]));}return a;};
     cout<<"FIELD "<<n<<" "<<l<<endl;run(ev(dd),ev(ee),mod);
    });
   }fq_nmod_ctx_clear(Kbase);
  }
 }
}
