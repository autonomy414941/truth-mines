#include <flint/fmpz.h>
#include <flint/fq_nmod.h>
#include <flint/nmod_poly.h>
#include <array>
#include <vector>
#include <map>
#include <set>
#include <fstream>
#include <iostream>
#include <algorithm>
using namespace std;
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
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <numeric>
#include <flint/fq_nmod_mat.h>
int main(){
 int typ,d;
 while(cin>>typ>>d){
  nmod_poly_t P;nmod_poly_init(P,19);for(int i=0,k;i<=d;i++){cin>>k;nmod_poly_set_coeff_ui(P,i,k);}
  fq_nmod_ctx_init_modulus(Kbase,P,"a");
  {
   F z;fq_nmod_gen(z.x,Kbase);F o(1),q1,q2,q0(-6),lam(5);
   if(typ)acc(q1,mul(z,z),12);else acc(q2,z,-10);
   acc(q0,q1,-8);acc(q0,q2,-17);acc(lam,q1,7);acc(lam,q2,16);
   fq_nmod_poly_t A;fq_nmod_poly_init(A,Kbase);
   fq_nmod_poly_set_coeff(A,0,q0.x,Kbase);fq_nmod_poly_set_coeff(A,1,q1.x,Kbase);
   fq_nmod_poly_set_coeff(A,2,q2.x,Kbase);fq_nmod_poly_set_coeff(A,3,o.x,Kbase);fq_nmod_poly_set_coeff(A,12,lam.x,Kbase);
   fq_nmod_poly_factor_t B;fq_nmod_poly_factor_init(B,Kbase);F unit;
   fq_nmod_poly_factor(B,unit.x,A,Kbase);
   F Ha(10);acc(Ha,q2,16);acc(Ha,lam,-11);F Hb(-160);if(typ){Hb=F();acc(Hb,z,168);}
   F f0(3);acc(f0,q1,1);acc(f0,q2,2);acc(f0,lam,12);F f1=q1;
   acc(f1,mul(lam,fp(z,11)),12);acc(f1,mul(z,q2),2);acc(f1,fp(z,2),3);
   if(typ){F t=z;acc(t,o,-1);acc(f1,mul(t,z),24);}else{F t=fp(z,2);acc(t,o,-1);acc(f1,t,-10);}
   F det=mul(Ha,f1);add(det,mul(Hb,f0));
   long long L=1;cout<<typ<<" "<<d<<" lambda="<<!lam.zero()<<" det="<<!det.zero()<<" factors";
   for(int i=0;i<B->num;i++){int k=fq_nmod_poly_degree(B->poly+i,Kbase);cout<<" "<<k<<":"<<B->exp[i];L=lcm(L,(long long)k);}
   cout<<" splitting="<<L*d<<endl;
   if(d>1){
    fmpz_t fieldSize;fmpz_init(fieldSize);unsigned long q=1;for(int h=0;h<d;h++)q*=19;fmpz_set_ui(fieldSize,q);
    vector<F> base;
    for(int i=0;i<B->num;i++){
     int n=fq_nmod_poly_degree(B->poly+i,Kbase);
     if(n==1){F x;fq_nmod_poly_get_coeff(x.x,B->poly+i,0,Kbase);F y;acc(y,x,-1);base.push_back(y);continue;}
     fq_nmod_poly_t x,y;fq_nmod_poly_init(x,Kbase);fq_nmod_poly_init(y,Kbase);
     fq_nmod_poly_set_coeff(x,1,o.x,Kbase);
     fq_nmod_mat_t M;fq_nmod_mat_init(M,n,n,Kbase);
     for(int k=0;k<n;k++){
      for(int j=0;j<n;j++)fq_nmod_poly_get_coeff(fq_nmod_mat_entry(M,j,k),x,j,Kbase);
      fq_nmod_poly_powmod_fmpz_binexp(y,x,fieldSize,B->poly+i,Kbase);fq_nmod_poly_swap(x,y,Kbase);
     }
     cout<<" orbit "<<n<<" rank "<<fq_nmod_mat_rank(M,Kbase)<<endl;
     fq_nmod_mat_clear(M,Kbase);fq_nmod_poly_clear(x,Kbase);fq_nmod_poly_clear(y,Kbase);
    }
    if(d==7||d==8){
     int ix9=-1;F third;int C=0;
     for(const F&r:base)if(!(r==o)&&!(r==z)){third=r;C++;}
     for(int i=0;i<B->num;i++)if(fq_nmod_poly_degree(B->poly+i,Kbase)==9)ix9=i;
     if(C!=1||ix9<0)return 3;
     fq_nmod_poly_struct x[13], *mod=B->poly+ix9;
     for(int j=0;j<13;j++)fq_nmod_poly_init(x+j,Kbase);
     fq_nmod_poly_set_coeff(x+1,0,o.x,Kbase);fq_nmod_poly_set_coeff(x+2,0,z.x,Kbase);fq_nmod_poly_set_coeff(x+3,0,third.x,Kbase);fq_nmod_poly_set_coeff(x+4,1,o.x,Kbase);
     for(int j=5;j<13;j++)fq_nmod_poly_powmod_fmpz_binexp(x+j,x+j-1,fieldSize,mod,Kbase);
     cout<<"TABLE "<<typ<<" "<<d<<endl;
     fq_nmod_poly_t prod,rem;fq_nmod_poly_init(prod,Kbase);fq_nmod_poly_init(rem,Kbase);
     for(int i=0;i<13;i++)for(int j=i;j<13;j++){
      fq_nmod_poly_mul(prod,x+i,x+j,Kbase);fq_nmod_poly_rem(rem,prod,mod,Kbase);
      cout<<i<<" "<<j;
      for(int k=0;k<9;k++){F v;fq_nmod_poly_get_coeff(v.x,rem,k,Kbase);
       for(int l=0;l<d;l++)cout<<" "<<nmod_poly_get_coeff_ui(v.x,l);}
      cout<<endl;
     }
     for(int i=0;i<13;i++)fq_nmod_poly_clear(x+i,Kbase);
     fq_nmod_poly_clear(prod,Kbase);fq_nmod_poly_clear(rem,Kbase);
    }
    fmpz_clear(fieldSize);
    for(const F&r:base){cout<<" base";for(int j=0;j<d;j++)cout<<" "<<nmod_poly_get_coeff_ui(r.x,j);cout<<endl;}
   }
   fq_nmod_poly_factor_clear(B,Kbase);fq_nmod_poly_clear(A,Kbase);
  }
  fq_nmod_ctx_clear(Kbase);nmod_poly_clear(P);
 }
}
