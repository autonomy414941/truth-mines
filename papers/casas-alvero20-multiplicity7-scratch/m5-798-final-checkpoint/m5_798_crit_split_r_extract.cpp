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
vector<array<int,3>> DB,DC;
void atlas(int n,const nmod_poly_t m){
 fq_nmod_ctx_init_modulus(Kbase,m,"v");
 {
 F d,z,o(1);fq_nmod_gen(d.x,Kbase);if(n==1)d=F(-long(nmod_poly_get_coeff_ui(m,0)));
 auto C=[&](const F&x){F v=sub(x,o);acc(v,sub(fp(x,12),o),-8);return v;};
 F cd=C(d);
 if(!d.zero()&&!(d==o)&&!cd.zero()){
  fq_nmod_poly_t A,B,G,P;for(auto *X:{A,B,G,P})fq_nmod_poly_init(X,Kbase);
  vector<F> dp(221);dp[0]=o;for(int j=1;j<(int)dp.size();j++)dp[j]=mul(dp[j-1],d);
  auto fill=[&](fq_nmod_poly_t X,const vector<array<int,3>>&D){
   vector<F> w(52);for(auto t:D)acc(w[t[0]],dp[t[1]],t[2]);
   for(int j=0;j<(int)w.size();j++)fq_nmod_poly_set_coeff(X,j,w[j].x,Kbase);
  };
  fill(A,DB);fill(B,DC);fq_nmod_poly_gcd(G,A,B,Kbase);
  fq_nmod_poly_factor_t L;fq_nmod_poly_factor_init(L,Kbase);F v;fq_nmod_poly_factor(L,v.x,G,Kbase);
  for(int i=0;i<L->num;i++){
   int h=fq_nmod_poly_degree(L->poly+i,Kbase);if(h!=1){cout<<"c extension "<<n<<" "<<h<<endl;continue;}
   F c,r;fq_nmod_poly_get_coeff(r.x,L->poly+i,0,Kbase);acc(c,r,-1);
   F q2;acc(q2,fp(c,3),-5);acc(q2,fp(c,2),-4);acc(q2,mul(c,fp(d,2)),-4);acc(q2,mul(c,d),8);
   F q3;acc(q3,fp(d,2),8);acc(q3,d,3);
   F p1(-5);add(p1,q2);add(p1,q3);
   F dp1(-23);acc(dp1,q2,2);acc(dp1,q3,3);
   auto T=[&](const F&x){F v;acc(v,fp(x,5),-3);acc(v,fp(x,4),-2);add(v,mul(q3,fp(x,3)));add(v,mul(q2,fp(x,2)));acc(v,p1,-1);acc(v,mul(dp1,sub(fp(x,12),o)),-8);return v;};
   F q1;acc(q1,mul(T(d),inv(cd)),-1);
   F K;acc(K,sub(dp1,sub(z,q1)),-8);
   if(K.zero())continue;
   F q0=sub(sub(sub(z,K),q1),p1);
   auto Q=[&](const F&x){F v=T(x);add(v,mul(C(x),q1));return v;};assert(c.zero()||Q(c).zero());
   fq_nmod_poly_zero(A,Kbase);fq_nmod_poly_zero(B,Kbase);
   F g=sub(z,q1);fq_nmod_poly_set_coeff(A,0,g.x,Kbase);
   g=F();acc(g,q2,10);fq_nmod_poly_set_coeff(A,1,g.x,Kbase);
   g=fp(d,2);acc(g,d,-2);fq_nmod_poly_set_coeff(A,2,g.x,Kbase);
   g=F(7);fq_nmod_poly_set_coeff(A,3,g.x,Kbase);g=F(3);fq_nmod_poly_set_coeff(A,4,g.x,Kbase);
   fq_nmod_poly_set_coeff(B,1,q0.x,Kbase);fq_nmod_poly_set_coeff(B,2,q1.x,Kbase);fq_nmod_poly_set_coeff(B,3,q2.x,Kbase);fq_nmod_poly_set_coeff(B,4,q3.x,Kbase);
   g=F(-2);fq_nmod_poly_set_coeff(B,5,g.x,Kbase);g=F(-3);fq_nmod_poly_set_coeff(B,6,g.x,Kbase);fq_nmod_poly_set_coeff(B,13,K.x,Kbase);
   fq_nmod_poly_gcd(P,A,B,Kbase);
   fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F v;fq_nmod_poly_factor(W,v.x,P,Kbase);
   for(int j=0;j<W->num;j++){int t=fq_nmod_poly_degree(W->poly+j,Kbase);if(t!=1){cout<<"b extension "<<n<<" "<<t<<endl;continue;}
    F b,k;fq_nmod_poly_get_coeff(k.x,W->poly+j,0,Kbase);acc(b,k,-1);
    F u(2);acc(u,d,-1);vector<F> us={d};if(u.zero()||Q(u).zero())us.push_back(u);
    for(auto &w:us){cout<<"CASE "<<n<<" "<<q0.zero();for(int j=0;j<=n;j++)cout<<" "<<nmod_poly_get_coeff_ui(m,j);
     for(auto &x:{b,c,d,w,K,q0})for(int j=0;j<n;j++)cout<<" "<<nmod_poly_get_coeff_ui(x.x,j);cout<<endl;
    }
   }
   fq_nmod_poly_factor_clear(W,Kbase);
  }
  fq_nmod_poly_factor_clear(L,Kbase);
  for(auto *X:{A,B,G,P})fq_nmod_poly_clear(X,Kbase);
 }else cout<<"exception "<<n<<" "<<d.zero()<<" "<<(d==o)<<" "<<cd.zero()<<endl;
 }
 fq_nmod_ctx_clear(Kbase);
}
int main(){
 ifstream in("m5-798-crit-split-r-atlas.log");string tag;in>>tag;int h,j;in>>h>>j;in>>tag>>h;
 vector<vector<int>> F;
 while(in>>tag){
  if(tag=="factor"){int n,t;in>>n>>t;vector<int> p(n+1);for(int &x:p)in>>x;F.push_back(p);}
  else if(tag=="FIRST_TERMS"||tag=="SECOND_TERMS"){int n;in>>n;auto &T=(tag=="FIRST_TERMS")?DB:DC;for(int i=0;i<n;i++){array<int,3> t;in>>t[0]>>t[1]>>t[2];T.push_back(t);}}
  else {cout<<"parse fail "<<tag<<endl;return 1;}
 }
 for(auto &f:F){nmod_poly_t p;nmod_poly_init(p,19);for(int j=0;j<(int)f.size();j++)nmod_poly_set_coeff_ui(p,j,f[j]);atlas(int(f.size())-1,p);nmod_poly_clear(p);}
}
