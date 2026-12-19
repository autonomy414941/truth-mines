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
vector<vector<int>> FACTOR[4];
vector<array<int,3>> TERMS[4],EQ[3];
F delta(const F&x,int n){F y,a(1);for(int i=0;i<n;i++){add(y,a);a=mul(a,x);}return y;}
void atlas(int db,const nmod_poly_t mod,int mode){
 fq_nmod_ctx_init_modulus(Kbase,mod,"v");
 {
 F d,o(1),z;fq_nmod_gen(d.x,Kbase);if(db==1)d=F(-long(nmod_poly_get_coeff_ui(mod,0)));
 if(!d.zero()&&!(d==o)){
  fq_nmod_poly_t A,B,C,G,U,V;for(auto *X:{A,B,C,G,U,V})fq_nmod_poly_init(X,Kbase);
  vector<F> dp(175);dp[0]=o;for(int j=1;j<175;j++)dp[j]=mul(dp[j-1],d);
  auto poly=[&](fq_nmod_poly_t X,const vector<array<int,3>>&T){vector<F> w(169);for(auto t:T)acc(w[t[1]],dp[t[0]],t[2]);for(int j=0;j<169;j++)fq_nmod_poly_set_coeff(X,j,w[j].x,Kbase);};
  poly(A,EQ[0]);poly(B,EQ[1]);poly(C,TERMS[mode]);fq_nmod_poly_gcd(G,A,B,Kbase);fq_nmod_poly_gcd(G,G,C,Kbase);
  fq_nmod_poly_factor_t L;fq_nmod_poly_factor_init(L,Kbase);F v;fq_nmod_poly_factor(L,v.x,G,Kbase);
  for(int i=0;i<L->num;i++){
   int h=fq_nmod_poly_degree(L->poly+i,Kbase);if(h!=1){cout<<"e extension "<<mode<<" "<<db<<" "<<h<<endl;continue;}
   F e,t;fq_nmod_poly_get_coeff(t.x,L->poly+i,0,Kbase);acc(e,t,-1);
   if(e.zero()||e==o)continue;
   F q3;acc(q3,fp(d,2),8);acc(q3,mul(d,e),3);F q4;acc(q4,e,-2);
   F K0(192);acc(K0,q3,5);acc(K0,q4,6);
   auto Aa=[&](const F&x){F w(1);acc(w,delta(x,12),7);return w;};
   auto Bb=[&](const F&x){F w=delta(x,2);acc(w,delta(x,12),16);return w;};
   auto Cc=[&](const F&x){F w=mul(K0,delta(x,12));acc(w,delta(x,5),16);add(w,mul(q4,delta(x,4)));add(w,mul(q3,delta(x,3)));return w;};
   F Ad=Aa(d),Ae=Aa(e),Bd=Bb(d),Be=Bb(e),Cd=Cc(d),Ce=Cc(e);
   F Dt=sub(mul(Ad,Be),mul(Ae,Bd));if(Dt.zero())continue;
   F q1=mul(sub(mul(Bd,Ce),mul(Be,Cd)),inv(Dt)),q2=mul(sub(mul(Ae,Cd),mul(Ad,Ce)),inv(Dt));
   F K=K0;acc(K,q1,7);acc(K,q2,16);if(K.zero())continue;
   F q0(-16);for(auto &v:{K,q4,q3,q2,q1})acc(q0,v,-1);
   auto Q=[&](const F&x){F y=q0;add(y,mul(q1,x));add(y,mul(q2,fp(x,2)));add(y,mul(q3,fp(x,3)));add(y,mul(q4,fp(x,4)));acc(y,fp(x,5),16);add(y,mul(K,fp(x,12)));return y;};
   auto Qd=[&](const F&x){F y=q1;acc(y,mul(q2,x),2);acc(y,mul(q3,fp(x,2)),3);acc(y,mul(q4,fp(x,3)),4);acc(y,fp(x,4),80);acc(y,mul(K,fp(x,11)),12);return y;};
   assert(Q(d).zero()&&Q(e).zero());fq_nmod_poly_zero(A,Kbase);fq_nmod_poly_zero(B,Kbase);fq_nmod_poly_zero(C,Kbase);
   F g=sub(z,q1);fq_nmod_poly_set_coeff(A,0,g.x,Kbase);
   g=F();acc(g,q2,10);fq_nmod_poly_set_coeff(A,1,g.x,Kbase);
   g=fp(d,2);acc(g,mul(d,e),-2);fq_nmod_poly_set_coeff(A,2,g.x,Kbase);
   g=F();acc(g,e,7);fq_nmod_poly_set_coeff(A,3,g.x,Kbase);g=F(3);fq_nmod_poly_set_coeff(A,4,g.x,Kbase);
   g=sub(z,q2);fq_nmod_poly_set_coeff(B,0,g.x,Kbase);
   g=F();acc(g,fp(d,2),-4);acc(g,mul(d,e),8);fq_nmod_poly_set_coeff(B,1,g.x,Kbase);
   g=F();acc(g,e,-4);fq_nmod_poly_set_coeff(B,2,g.x,Kbase);g=F(-5);fq_nmod_poly_set_coeff(B,3,g.x,Kbase);
   fq_nmod_poly_set_coeff(C,0,q0.x,Kbase);fq_nmod_poly_set_coeff(C,1,q1.x,Kbase);fq_nmod_poly_set_coeff(C,2,q2.x,Kbase);fq_nmod_poly_set_coeff(C,3,q3.x,Kbase);fq_nmod_poly_set_coeff(C,4,q4.x,Kbase);
   g=F(16);fq_nmod_poly_set_coeff(C,5,g.x,Kbase);fq_nmod_poly_set_coeff(C,12,K.x,Kbase);
   fq_nmod_poly_gcd(U,A,C,Kbase);fq_nmod_poly_gcd(V,B,C,Kbase);
   if(fq_nmod_poly_degree(U,Kbase)<1||fq_nmod_poly_degree(V,Kbase)<1)continue;
   auto roots=[&](fq_nmod_poly_t U){
    vector<F> r;fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F w;fq_nmod_poly_factor(W,w.x,U,Kbase);
    for(int j=0;j<W->num;j++){
     int h=fq_nmod_poly_degree(W->poly+j,Kbase);if(h!=1){cout<<"bc extension "<<mode<<" "<<db<<" "<<h<<endl;continue;}
     F x,g;fq_nmod_poly_get_coeff(g.x,W->poly+j,0,Kbase);acc(x,g,-1);if(!x.zero())r.push_back(x);
    }
    fq_nmod_poly_factor_clear(W,Kbase);return r;
   };
   auto Bs=roots(U),Cs=roots(V);
   for(auto &b:Bs)for(auto &c:Cs){
    if(Qd(e).zero()){cout<<"repeat e "<<db<<" "<<q0.zero();for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);for(auto &x:{b,c,d,e,K,q0})for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(x.x,j);cout<<endl;continue;}
    vector<F> us={d};F u;acc(u,e,2);acc(u,d,-1);if(!(u==d)&&(u.zero()||Q(u).zero()))us.push_back(u);
    for(auto &u:us){cout<<"CASE "<<db<<" "<<q0.zero();for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
     for(auto &x:{b,c,d,e,u,K,q0})for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(x.x,j);cout<<endl;}
   }
  }
  fq_nmod_poly_factor_clear(L,Kbase);for(auto *X:{A,B,C,G,U,V})fq_nmod_poly_clear(X,Kbase);
 }
 }
 fq_nmod_ctx_clear(Kbase);
}
int main(){
 ifstream f("m5-799-outer-four-sieved.log");string s;int ci=0;int h;
 while(f>>s){
  if(s=="factor"){int j,k,n;f>>j>>k>>n;vector<int> v(k+1);for(auto &a:v)f>>a;FACTOR[j].push_back(v);}
  else if(s=="constraint"){int j,n;f>>j>>n;for(int i=0;i<n;i++){array<int,3> t;f>>t[0]>>t[1]>>t[2];TERMS[j].push_back(t);}}
  else if(s=="terms"){int n;f>>n;for(int i=0;i<n;i++){array<int,3> t;f>>t[0]>>t[1]>>t[2];EQ[ci].push_back(t);}ci++;}
  else getline(f,s);
 }
 assert(ci==3);
 for(int j=0;j<4;j++)for(auto &v:FACTOR[j]){int n=v.size()-1;nmod_poly_t m;nmod_poly_init(m,19);for(int k=0;k<=n;k++)nmod_poly_set_coeff_ui(m,k,v[k]);atlas(n,m,j);nmod_poly_clear(m);}
}
