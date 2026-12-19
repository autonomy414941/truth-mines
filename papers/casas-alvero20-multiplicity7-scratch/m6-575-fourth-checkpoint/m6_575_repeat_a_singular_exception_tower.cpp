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
using Term=array<int,3>;
array<vector<Term>,3> T;
int Cn(int n,int k){int v=1;for(int i=0;i<k;i++)v=v*(n-i)/(i+1);return v;}
F L(int j,const F&x){
 F z;
 for(int i=0;i<=10;i++){int n=i+2,a=0; if(n<=j)a=j-n+1;a-=8*j*(13-n);acc(z,fp(x,i),a);}
 return z;
}
void handle(const F&d,const F&e,const vector<int>& m){
 F o(1);if(d.zero()||e.zero()||d==o||e==o)return;
 vector<F> q(7);q[6]=F(-1);q[5]=F(13);
 q[4]=mul(F(2),fp(e,2));acc(q[4],e,-4);
 q[3]=fp(d,3);acc(q[3],fp(d,2),-3);acc(q[3],mul(d,fp(e,2)),-3);acc(q[3],mul(d,e),6);
 auto B=[&](const F&x){F a=L(2,x);acc(a,L(1,x),-14*(Cn(9,7)-1+16));return a;};
 auto C=[&](const F&x){F a;for(int j=3;j<=6;j++){F z=L(j,x);acc(z,L(1,x),-14*(Cn(j+7,7)-1+8*j));add(a,mul(q[j],z));}return a;};
 F t=B(d).zero()?e:d;
 if(B(t).zero()){if(C(d).zero()&&C(e).zero())cout<<"BOTH_DENOM "<<m.size()-1<<endl;return;}
 acc(q[2],mul(C(t),inv(B(t))),-1);
 for(int j=2;j<=6;j++)acc(q[1],q[j],-14*(Cn(j+7,7)-1+8*j));
 F K;for(int j=1;j<=6;j++)acc(K,q[j],-8*j);if(K.zero())return;
 F q0=mul(K,F(-1));for(auto &z:q)acc(q0,z,-1);
 auto Q=[&](const F&x){F z=q0;add(z,mul(K,fp(x,12)));for(int j=1;j<=6;j++)add(z,mul(q[j],fp(x,j)));return z;};
 if(!Q(d).zero()||!Q(e).zero())return;
 auto V=[&](const F&x){F z=q[2];for(int j=3;j<=6;j++)acc(z,mul(q[j],fp(x,j-2)),Cn(j+7,9));return z;};
 auto W=[&](const F&x){F z=q[1];for(int j=2;j<=6;j++)acc(z,mul(q[j],fp(x,j-1)),Cn(j+7,8));return z;};
 P cc,bb,ee,g,gg;evalpoly(cc,4,V);evalpoly(bb,5,W);evalpoly(ee,12,Q);fq_nmod_poly_gcd(g.v,cc.v,ee.v,Kbase);fq_nmod_poly_gcd(gg.v,bb.v,ee.v,Kbase);
 roots(g,[&](int h,const F&c,auto){
  if(h!=1){cout<<"CEXT "<<m.size()-1<<" "<<h<<endl;return;}if(c.zero())return;
  auto pr=[&](const F&b){cout<<"CASE "<<m.size()-1;for(int j:m)cout<<" "<<j;for(auto x:{b,c,d,e,K,q0})out(x);for(auto x:q)out(x);cout<<endl;};
  if(q0.zero()&&q[1].zero())pr(F(0));
  roots(gg,[&](int h,const F&b,auto){if(h!=1)cout<<"BEXT "<<m.size()-1<<" "<<h<<endl;else if(!b.zero())pr(b);});
 });
}
void run(const F&a,const F&e){
 F d0(1);auto M=[&](int j){F v(8*j-1);acc(v,fp(a,j),Cn(7+j,7));return v;};
 F inv1=inv(M(1));F A1=L(1,a);auto R=[&](int j){return sub(L(j,a),mul(mul(A1,inv1),M(j)));};
 assert(R(2).zero()&&!R(3).zero());
 vector<F> q(7);q[6]=F(-1);q[5]=F(13);q[4]=mul(F(2),fp(e,2));acc(q[4],e,-4);
 F t;for(int j=4;j<=6;j++)acc(t,mul(R(j),q[j]),-1);q[3]=mul(t,inv(R(3)));
 auto B=[&](const F&x){return sub(L(2,x),mul(mul(inv1,M(2)),L(1,x)));};
 auto C=[&](const F&x){F z;for(int j=3;j<=6;j++)add(z,mul(q[j],sub(L(j,x),mul(mul(inv1,M(j)),L(1,x)))));return z;};
 P poly;evalpoly(poly,3,[&](const F&d){F v=fp(d,3);acc(v,fp(d,2),-3);acc(v,mul(d,fp(e,2)),-3);acc(v,mul(d,e),6);return sub(v,q[3]);});
 roots(poly,[&](int h,const F&d,auto){
  if(h!=1){cout<<"DEXT "<<h<<endl;return;}
  if(d==F(1)||B(d).zero()){
   if(d==F(1)||C(d).zero()){cout<<"FREE";out(d);cout<<endl;}return;
  }
  q[2]=mul(mul(F(-1),C(d)),inv(B(d)));q[1]=F();
  for(int j=2;j<=6;j++)acc(q[1],mul(inv1,mul(M(j),q[j])),-1);
  F K;for(int j=1;j<=6;j++)acc(K,q[j],-8*j);if(K.zero())return;
  F q0=mul(K,F(-1));for(auto &x:q)acc(q0,x,-1);
  P A,G;evalpoly(A,12,[&](const F&x){F z=q0;add(z,mul(K,fp(x,12)));for(int j=1;j<=6;j++)add(z,mul(q[j],fp(x,j)));return z;});
  int keep=1;
  for(int k:{1,2}){P B;evalpoly(B,6-k,[&](const F&x){F z;for(int j=k;j<=6;j++)acc(z,mul(q[j],fp(x,j-k)),Cn(j+7,7+k));return z;});
   fq_nmod_poly_gcd(G.v,A.v,B.v,Kbase);cout<<"COMMON "<<k<<" "<<fq_nmod_poly_degree(G.v,Kbase)<<endl;if(fq_nmod_poly_degree(G.v,Kbase)==0)keep=0;}
  if(keep){cout<<"CASE";out(d);cout<<endl;}
 });
}
int main(){vector<int>mod={12,15,2,10,11,1,1,14,10,1};for(int mode:{0,1}){
 int n=mode?6:54;
 nmod_poly_t p;nmod_poly_init(p,19);nmod_poly_set_coeff_ui(p,0,mode?3:18);nmod_poly_set_coeff_ui(p,1,1);nmod_poly_set_coeff_ui(p,n,1);fq_nmod_ctx_init_modulus(Kbase,p,"t");
 {F a(9);if(mode==0){P pol;for(int i=0;i<=9;i++)pol.s(i,F(mod[i]));int found=0;
 roots(pol,[&](int k,const F&z,auto){assert(k==1);if(!found)a=z;found++;});assert(found==9);}
 for(auto e:{F(1),a}){cout<<"MODE "<<mode<<" e=a "<<(e==a)<<endl;run(a,e);}}
 fq_nmod_ctx_clear(Kbase);nmod_poly_clear(p);
}}
