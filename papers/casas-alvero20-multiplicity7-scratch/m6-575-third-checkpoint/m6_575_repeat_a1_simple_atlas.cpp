#include <sstream>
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
vector<array<int,3>> TERMS[4][2];
vector<vector<int>> FACTORS[4];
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
long bn(int n,int k){long r=1;if(k>n)return 0;for(int j=1;j<=k;j++)r=r*(n-j+1)/j;return r;}
void run(int mode,const F&t,const vector<int>&m){
 F d=mode==0?F(0):mode==1?F(1):t,e=mode==2?F(0):mode==3?F(1):t;
 auto test=[&](const F&c){
 if(c.zero())return;vector<F> q(7);q[6]=F(-1);q[5]=F(13);
 q[4]=mul(F(2),fp(e,2));acc(q[4],e,-4);
 q[3]=fp(d,3);acc(q[3],fp(d,2),-3);acc(q[3],mul(d,fp(e,2)),-3);acc(q[3],mul(d,e),6);
 for(int j=3;j<=6;j++)acc(q[2],mul(q[j],fp(c,j-2)),-bn(7+j,9));
 for(int j=2;j<=6;j++)acc(q[1],q[j],-p(bn(7+j,7)-1+8*j)*14);
 F K;for(int j=1;j<=6;j++)acc(K,q[j],-8*j);if(K.zero())return;
 F q0=mul(K,F(-1));for(auto &x:q)acc(q0,x,-1);
 auto Q=[&](const F&x){F z=q0;add(z,mul(K,fp(x,12)));for(int j=1;j<=6;j++)add(z,mul(q[j],fp(x,j)));return z;};
 if(!Q(c).zero()||!Q(d).zero()||!Q(e).zero())return;
 P A,B,g;
 evalpoly(A,12,Q);evalpoly(B,5,[&](const F&x){F z;for(int j=1;j<=6;j++)acc(z,mul(q[j],fp(x,j-1)),bn(7+j,8));return z;});fq_nmod_poly_gcd(g.v,A.v,B.v,Kbase);
 auto print=[&](const F&v){cout<<"CASE "<<mode<<" "<<m.size()-1;for(int j:m)cout<<" "<<j;for(auto x:{v,c,d,e,K,q0})out(x);for(auto x:q)out(x);cout<<endl;};
 if(q0.zero()&&q[1].zero())print(F(0)); // exterior residual b=0 with actual b nonzero forces q1=0
 roots(g,[&](int h,const F&v,auto){if(h!=1){cout<<"BEXT "<<mode<<" "<<m.size()-1<<" "<<h<<endl;return;}if(!v.zero())print(v);});
 };
 P a,b,g;for(int i=0;i<2;i++)for(auto [j,k,v]:TERMS[mode][i]){P& h=i?b:a;F z;fq_nmod_poly_get_coeff(z.x,h.v,j,Kbase);acc(z,fp(t,k),v);h.s(j,z);}
 fq_nmod_poly_gcd(g.v,a.v,b.v,Kbase);
 roots(g,[&](int h,const F&v,auto){if(h!=1)cout<<"CEXT "<<mode<<" "<<m.size()-1<<" "<<h<<endl;else test(v);});
}
int main(){ifstream in("m6-575-repeat-a1-simple-projection.log");string s,line;int mode=-1,i=0;while(getline(in,line)){istringstream ls(line);int n;ls>>s>>n;if(s=="BOTH"||s=="MODE"){mode++;i=0;}else if(s=="FACTOR"){vector<int>m(n+1);for(int& x:m)ls>>x;int u=1;while(p(u*m.back())!=1)u++;for(int& x:m)x=p(u*x);FACTORS[mode].push_back(m);}else if(s=="TERMS"){while(n--){int a,b,c;in>>a>>b>>c;TERMS[mode][i].push_back({a,b,c});}getline(in,line);i++;}}
 for(int k=0;k<4;k++)for(auto m:FACTORS[k]){int n=m.size()-1;nmod_poly_t q;nmod_poly_init(q,19);for(int j=0;j<=n;j++)nmod_poly_set_coeff_ui(q,j,m[j]);fq_nmod_ctx_init_modulus(Kbase,q,"t");{F t;if(n==1)t=F(-m[0]);else fq_nmod_gen(t.x,Kbase);run(k,t,m);}fq_nmod_ctx_clear(Kbase);nmod_poly_clear(q);}cout<<"DONE"<<endl;
}
