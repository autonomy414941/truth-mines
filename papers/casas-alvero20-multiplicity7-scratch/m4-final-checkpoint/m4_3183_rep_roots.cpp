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
 fmpz_t prime;fmpz_init_set_ui(prime,19);
 int data[][5]={{18,18,1,6,1},{0,7,8,7,8},{0,1,5,9,5}};
 for(auto &a:data){
 int b=a[0],c=a[1],d=a[2],e=a[3];
 int q3=-11*d,q2=15*c*d+2*c*c,q1=-9*q2*b+d*b*b+6*b*b*b,k=7*q1+16*q2+5*q3+6,q0=-8*q1-17*q2-6*q3-7;
 fq_nmod_ctx_init(Kbase,prime,e,"A");
 {
 F t;fq_nmod_poly_t Q;fq_nmod_poly_init(Q,Kbase);
 for(auto ij:{pair{0,q0},pair{1,q1},pair{2,q2},pair{3,q3},pair{4,1},pair{12,k}}){F w(ij.second);fq_nmod_poly_set_coeff(Q,ij.first,w.x,Kbase);}
 fq_nmod_poly_factor_t L;fq_nmod_poly_factor_init(L,Kbase);fq_nmod_poly_factor(L,t.x,Q,Kbase);
 const auto *f=fq_nmod_ctx_modulus(Kbase);
 cout<<"FIELD "<<b<<" "<<c<<" "<<d<<" "<<e<<" "<<a[4];for(int i=0;i<=e;i++)cout<<" "<<nmod_poly_get_coeff_ui(f,i);cout<<endl;
 for(int i=-1;i<L->num;i++){F r;
 if(i>=0){assert(fq_nmod_poly_degree(L->poly+i,Kbase)==1);F s;fq_nmod_poly_get_coeff(s.x,L->poly+i,0,Kbase);acc(r,s,-1);}
 cout<<"ROOT";for(int j=0;j<e;j++)cout<<" "<<nmod_poly_get_coeff_ui(r.x,j);cout<<endl;
 }
 fq_nmod_poly_factor_clear(L,Kbase);fq_nmod_poly_clear(Q,Kbase);
 }
 fq_nmod_ctx_clear(Kbase);
 }
 fmpz_clear(prime);
}
