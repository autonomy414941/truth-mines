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
int main(){
 int m[10]={12,15,2,10,11,1,1,14,10,1};
 nmod_poly_t mod;nmod_poly_init(mod,19);for(int i=0;i<=9;i++)nmod_poly_set_coeff_ui(mod,i,m[i]);fq_nmod_ctx_init_modulus(Kbase,mod,"t");
 {
 fq_nmod_mpoly_ctx_t C;fq_nmod_mpoly_ctx_init(C,2,ORD_LEX,Kbase);
 fq_nmod_mpoly_t D,N,Q,H3,H2,H1,R;for(auto f:{D,N,Q,H3,H2,H1,R})fq_nmod_mpoly_init(f,C);
 ifstream in("m6-575-repeat-a-singular9.log");
 F a;fq_nmod_gen(a.x,Kbase);vector<F> pw(40);for(int i=0;i<40;i++)pw[i]=fp(a,i);
 for(auto f:{D,N,Q,H3,H2,H1}){string t;int n;in>>t>>n;assert(t=="TERMS");
 for(int i=0;i<n;i++){int k,v;ulong e[2];in>>k>>e[0]>>e[1]>>v;F z;fq_nmod_mpoly_get_coeff_fq_nmod_ui(z.x,f,e,C);acc(z,pw.at(k),v);fq_nmod_mpoly_set_coeff_fq_nmod_ui(f,z.x,e,C);}}
 P l,n,common,g,h;assert(fq_nmod_mpoly_get_fq_nmod_poly(l.v,D,1,C));assert(fq_nmod_mpoly_get_fq_nmod_poly(n.v,N,1,C));
 fq_nmod_poly_gcd(g.v,l.v,n.v,Kbase);
 cout<<"DEN DEG "<<fq_nmod_poly_degree(g.v,Kbase)<<endl;
 roots(g,[&](int k,const F&e,auto){cout<<"DEN "<<k;if(k==1)out(e);cout<<endl;});
 for(auto f:{H3,H2,H1}){
 assert(fq_nmod_mpoly_resultant(R,Q,f,0,C));P v;assert(fq_nmod_mpoly_get_fq_nmod_poly(v.v,R,1,C));
 cout<<"RES "<<fq_nmod_poly_degree(v.v,Kbase)<<endl;
 fq_nmod_poly_gcd(g.v,common.v,v.v,Kbase);fq_nmod_poly_swap(common.v,g.v,Kbase);
 }
 roots(common,[&](int k,const F&e,auto f){
 if(k==1){F y;fq_nmod_poly_evaluate_fq_nmod(y.x,l.v,e.x,Kbase);if(y.zero()||e==F(1))return;}
 else{P rr;fq_nmod_poly_gcd(rr.v,l.v,f,Kbase);if(fq_nmod_poly_degree(rr.v,Kbase)==k)return;}
 cout<<"LIVE "<<k;if(k==1)out(e);cout<<endl;
 });
 for(auto f:{D,N,Q,H3,H2,H1,R})fq_nmod_mpoly_clear(f,C);fq_nmod_mpoly_ctx_clear(C);
 }
 fq_nmod_ctx_clear(Kbase);nmod_poly_clear(mod);
}
