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
#include <numeric>
void poly(fq_nmod_poly_t q,const vector<F>&coef){for(int j=0;j<(int)coef.size();j++)fq_nmod_poly_set_coeff(q,j,coef[j].x,Kbase);}
F ev(const vector<int>&w,const F&v){F y;for(int j=(int)w.size()-1;j>=0;j--){y=mul(y,v);acc(y,F(1),w[j]);}return y;}
void atlas(int d,const vector<int>&P,const vector<vector<int>>&V){
 fmpz_t p;fmpz_init_set_ui(p,19);
 nmod_poly_t m;nmod_poly_init(m,19);for(int j=0;j<=d;j++)nmod_poly_set_coeff_ui(m,j,P[j]);
 fq_nmod_ctx_init_modulus(Kbase,m,"a");
 int lcm=1,sf=1,qzero=0;
 {
 F a;fq_nmod_gen(a.x,Kbase);if(d==1)a=F(-P[0]);vector<F> Q;
 for(int i=5;i<11;i++)Q.push_back(ev(V[i],a));qzero=Q[0].zero();
 fq_nmod_poly_t Z;fq_nmod_poly_init(Z,Kbase);poly(Z,Q);
 fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F v;fq_nmod_poly_factor(W,v.x,Z,Kbase);
 for(int j=0;j<W->num;j++){lcm=std::lcm(lcm,(int)fq_nmod_poly_degree(W->poly+j,Kbase));if(W->exp[j]>1)sf=0;}
 fq_nmod_poly_factor_clear(W,Kbase);fq_nmod_poly_clear(Z,Kbase);
 }
 fq_nmod_ctx_clear(Kbase);
 int D=d*lcm;fq_nmod_ctx_init(Kbase,p,D,"g");
 {
 F a;
 if(d==1){a=F(-P[0]);}
 else{
  vector<F> p0;for(int w:P)p0.push_back(F(w));
  fq_nmod_poly_t Z;fq_nmod_poly_init(Z,Kbase);poly(Z,p0);
  fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F v;fq_nmod_poly_factor(W,v.x,Z,Kbase);
  assert(W->num==d);F y;fq_nmod_poly_get_coeff(y.x,W->poly,0,Kbase);acc(a,y,-1);fq_nmod_poly_factor_clear(W,Kbase);fq_nmod_poly_clear(Z,Kbase);
 }
 vector<F> Z;for(auto w:V)Z.push_back(ev(w,a));
 fq_nmod_poly_t Q;fq_nmod_poly_init(Q,Kbase);poly(Q,vector<F>(Z.begin()+5,Z.end()));
 fq_nmod_poly_factor_t L;fq_nmod_poly_factor_init(L,Kbase);F v;fq_nmod_poly_factor(L,v.x,Q,Kbase);
 cout<<"PROFILE "<<D<<" "<<sf<<" "<<qzero;auto G=fq_nmod_ctx_modulus(Kbase);
 for(int j=0;j<=D;j++)cout<<" "<<nmod_poly_get_coeff_ui(G,j);
 for(int i=0;i<5;i++)for(int j=0;j<D;j++)cout<<" "<<nmod_poly_get_coeff_ui(Z[i].x,j);
 cout<<endl;
 F z;
 if(!qzero){cout<<"ROOT 0";for(int j=0;j<D;j++)cout<<" 0";cout<<endl;}
 for(int i=0;i<L->num;i++){assert(fq_nmod_poly_degree(L->poly+i,Kbase)==1);F t,y;fq_nmod_poly_get_coeff(t.x,L->poly+i,0,Kbase);acc(y,t,-1);cout<<"ROOT "<<L->exp[i];for(int j=0;j<D;j++)cout<<" "<<nmod_poly_get_coeff_ui(y.x,j);cout<<endl;}
 fq_nmod_poly_factor_clear(L,Kbase);fq_nmod_poly_clear(Q,Kbase);
 }
 fq_nmod_ctx_clear(Kbase);nmod_poly_clear(m);fmpz_clear(p);
}
int main(){int D;while(cin>>D){vector<int> P(D+1);for(int &x:P)cin>>x;vector<vector<int>> V(11,vector<int>(D));for(auto &w:V)for(int &x:w)cin>>x;atlas(D,P,V);}}
