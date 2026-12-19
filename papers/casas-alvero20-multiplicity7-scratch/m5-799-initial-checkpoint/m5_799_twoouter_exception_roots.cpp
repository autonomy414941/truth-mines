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
int main(){
 fmpz_t p;fmpz_init_set_ui(p,19);int data[][5]={{8,17,0,17,5},{1,14,0,3,5},{17,0,17,2,6},{1,0,17,2,6}};
 for(auto &v:data){
  int b=v[0],c=v[1],d=v[2],K=v[3],nx=v[4];fq_nmod_ctx_init(Kbase,p,nx,"a");
  {
  int q2=-5*c*c*c-4*c*d*d,q1=3*b*b*b*b+b*b*d*d+10*q2*b;
  fq_nmod_poly_t Q;fq_nmod_poly_init(Q,Kbase);
  for(auto t:{pair{1,q1},pair{2,q2},pair{3,8*d*d},pair{5,16},pair{12,K}}){F z(t.second);fq_nmod_poly_set_coeff(Q,t.first,z.x,Kbase);}
  fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F s;fq_nmod_poly_factor(W,s.x,Q,Kbase);
  auto G=fq_nmod_ctx_modulus(Kbase);cout<<"PROFILE "<<b<<" "<<c<<" "<<d<<" "<<K<<" "<<nx;
  for(int j=0;j<=nx;j++)cout<<" "<<nmod_poly_get_coeff_ui(G,j);cout<<endl;
  for(int i=0;i<W->num;i++){assert(fq_nmod_poly_degree(W->poly+i,Kbase)==1);F a,t;fq_nmod_poly_get_coeff(t.x,W->poly+i,0,Kbase);acc(a,t,-1);
  cout<<"ROOT "<<W->exp[i];for(int j=0;j<nx;j++)cout<<" "<<nmod_poly_get_coeff_ui(a.x,j);cout<<endl;}
  fq_nmod_poly_factor_clear(W,Kbase);fq_nmod_poly_clear(Q,Kbase);
  }
  fq_nmod_ctx_clear(Kbase);
 }
 fmpz_clear(p);
}
