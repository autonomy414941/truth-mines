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
vector<array<int,4>> TERMS[6];
struct P { fq_nmod_poly_t v; P(){fq_nmod_poly_init(v,Kbase);} ~P(){fq_nmod_poly_clear(v,Kbase);} void s(int i,const F&a){fq_nmod_poly_set_coeff(v,i,a.x,Kbase);} };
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

void point(int db,const nmod_poly_t mod,const F&c,const F&d,const F&e){
 F b,a(1);
 F q4;acc(q4,e,10);F q3;acc(q3,fp(d,2),17);acc(q3,mul(d,e),4);
 F q2;acc(q2,fp(c,3),6);acc(q2,mul(e,fp(c,2)),1);acc(q2,mul(c,fp(d,2)),1);acc(q2,mul(mul(c,d),e),17);
 F q1;acc(q1,fp(b,4),3);acc(q1,mul(e,fp(b,3)),7);F w=fp(d,2);acc(w,mul(d,e),-2);add(q1,mul(w,fp(b,2)));acc(q1,mul(q2,b),10);
 F K(12*15);acc(K,q1,7);acc(K,q2,16);acc(K,q3,5);acc(K,q4,6);
 if(!K.zero()){
 F q0(-15);for(auto &v:{q1,q2,q3,q4,K})acc(q0,v,-1);
 auto Q=[&](const F&x){F t=q0;add(t,mul(q1,x));add(t,mul(q2,fp(x,2)));add(t,mul(q3,fp(x,3)));add(t,mul(q4,fp(x,4)));acc(t,fp(x,5),15);add(t,mul(K,fp(x,12)));return t;};
 auto D=[&](const F&x){F t=q1;acc(t,mul(q2,x),2);acc(t,mul(q3,fp(x,2)),3);acc(t,mul(q4,fp(x,3)),4);acc(t,fp(x,4),80);acc(t,mul(K,fp(x,11)),12);return t;};
 assert(Q(c).zero()&&Q(d).zero()&&Q(e).zero());
 {P p2,q,g;
 auto U=[&](const F&r){F u;acc(u,e,7);acc(u,r,13);return u;};
 evalpoly(p2,13,[&](const F&x){return mul(x,Q(x));});
 evalpoly(q,13,[&](const F&x){F u=U(x);return mul(u,Q(u));});
 fq_nmod_poly_gcd(g.v,p2.v,q.v,Kbase);
 roots(g,[&](int k,const F&r,auto f){
  if(k!=1){cout<<"REXT "<<db<<" "<<k<<endl;return;}
  F u=U(r);cout<<"CASE 234 "<<db;for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
  for(auto &v:{a,b,c,d,e,u,r,K,q0})out(v);cout<<endl;
 });
 }
 }
}

F coef(const vector<F>&p,const F&v){
 F y;for(int i=(int)p.size()-1;i>=0;i--){y=mul(y,v);add(y,p[i]);}return y;
}
void atlas(int db,const nmod_poly_t mod) {
 fq_nmod_ctx_init_modulus(Kbase,mod,"v");
 {
 F c,z,o(1);fq_nmod_gen(c.x,Kbase);if(db==1)c=F(-long(nmod_poly_get_coeff_ui(mod,0)));
 if(!c.zero()&&!(c==o)){
  vector<F> cp(158);cp[0]=o;for(int i=1;i<(int)cp.size();i++)cp[i]=mul(cp[i-1],c);
  vector<F> a(25),b(25);for(auto t:TERMS[3])acc(a[t[1]],cp[t[0]],t[3]);for(auto t:TERMS[4])acc(b[t[1]],cp[t[0]],t[3]);
  fq_nmod_poly_t A,B,G,P;for(auto *w:{A,B,G,P})fq_nmod_poly_init(w,Kbase);
  for(int i=0;i<25;i++){fq_nmod_poly_set_coeff(A,i,a[i].x,Kbase);fq_nmod_poly_set_coeff(B,i,b[i].x,Kbase);}
  fq_nmod_poly_gcd(G,A,B,Kbase);fq_nmod_poly_factor_t L;fq_nmod_poly_factor_init(L,Kbase);F l;fq_nmod_poly_factor(L,l.x,G,Kbase);
  for(int i=0;i<L->num;i++){
   int k=fq_nmod_poly_degree(L->poly+i,Kbase);if(k!=1){cout<<"d extension "<<db<<" "<<k<<endl;continue;}
   F d,v;fq_nmod_poly_get_coeff(v.x,L->poly+i,0,Kbase);acc(d,v,-1);
   if(d.zero()||d==o)continue;
   vector<F> dp(25);dp[0]=o;for(int k=1;k<25;k++)dp[k]=mul(dp[k-1],d);
   vector<F> w[3]={vector<F>(14),vector<F>(14),vector<F>(14)};
   for(int k=0;k<3;k++)for(auto t:TERMS[k])acc(w[k][t[2]],mul(cp[t[0]],dp[t[1]]),t[3]);
   bool found=false;F e;
   for(int k=0;k<2;k++)if(!w[k][1].zero()){e=mul(sub(z,w[k][0]),inv(w[k][1]));found=true;break;}
   if(!found){
    if(w[0][0].zero()&&w[1][0].zero())cout<<"exception affine "<<db<<endl;
    continue;
   }
   if(e.zero()||e==o)continue;
   if(coef(w[0],e).zero()&&coef(w[1],e).zero()&&coef(w[2],e).zero())point(db,mod,c,d,e);
  }
  fq_nmod_poly_factor_clear(L,Kbase);for(auto *w:{A,B,G,P})fq_nmod_poly_clear(w,Kbase);
 }
 }
 fq_nmod_ctx_clear(Kbase);
}
int main(){
 ifstream in("m5-2207-threeouter-b0.log");string s;getline(in,s);getline(in,s);getline(in,s);vector<vector<int>> F;int group=0;
 while(in>>s){
  if(s=="factor"){int k,n;in>>k>>n;vector<int> w(k+1);for(int &u:w)in>>u;F.push_back(w);}
  else if(s=="terms"){int n;in>>n;for(int j=0;j<n;j++){array<int,4> t;in>>t[0]>>t[1]>>t[2]>>t[3];TERMS[group].push_back(t);}group++;}
  else{cout<<"parse fail "<<s<<endl;return 1;}
 }
 for(auto &P:F){int n=P.size()-1;nmod_poly_t m;nmod_poly_init(m,19);for(int j=0;j<=n;j++)nmod_poly_set_coeff_ui(m,j,P[j]);atlas(n,m);nmod_poly_clear(m);}
}
