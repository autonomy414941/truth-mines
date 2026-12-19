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
 int typ,d,no=-1;int spl[]={5,60,72,0,0,36,6,6,21,42,49};
 while(cin>>typ>>d){
  ++no;vector<int> f(d+1);for(int &i:f)cin>>i;
  int D=spl[no];if(!D)continue;flint_rand_t rng;flint_randinit(rng);flint_randseed(rng,121+typ,313);
  nmod_poly_t P;nmod_poly_init(P,19);nmod_poly_randtest_monic_irreducible(P,rng,D+1);
  fq_nmod_ctx_init_modulus(Kbase,P,"a");
  {
   F z,o(1);fq_nmod_poly_t A;fq_nmod_poly_init(A,Kbase);
   fq_nmod_poly_factor_t B;fq_nmod_poly_factor_init(B,Kbase);F unit;
   for(int i=0;i<=d;i++){F v(f[i]);fq_nmod_poly_set_coeff(A,i,v.x,Kbase);}
   fq_nmod_poly_factor(B,unit.x,A,Kbase);if(B->num!=d)return 2;
   fq_nmod_poly_get_coeff(z.x,B->poly+0,0,Kbase);F y;acc(y,z,-1);z=y;
   fq_nmod_poly_zero(A,Kbase);
   F q1,q2,q3,q0(-7),lam(6);
   if(typ==1)acc(q1,fp(z,3),6);if(typ==2)acc(q2,fp(z,2),2);if(typ==3)acc(q3,z,-11);
   acc(q0,q1,-8);acc(q0,q2,-17);acc(q0,q3,-6);acc(lam,q1,7);acc(lam,q2,16);acc(lam,q3,5);
   fq_nmod_poly_set_coeff(A,0,q0.x,Kbase);fq_nmod_poly_set_coeff(A,1,q1.x,Kbase);
   fq_nmod_poly_set_coeff(A,2,q2.x,Kbase);fq_nmod_poly_set_coeff(A,3,q3.x,Kbase);fq_nmod_poly_set_coeff(A,4,o.x,Kbase);fq_nmod_poly_set_coeff(A,12,lam.x,Kbase);
   fq_nmod_poly_factor(B,unit.x,A,Kbase);
   vector<F> roots={F(0),o};int zi=1;if(!(z==o)){zi=2;roots.push_back(z);}
   for(int i=0;i<B->num;i++){F x;fq_nmod_poly_get_coeff(x.x,B->poly+i,0,Kbase);F y;acc(y,x,-1);if(find(roots.begin(),roots.end(),y)==roots.end())roots.push_back(y);}
   if(roots.size()!=13)return 3;
   cout<<"TABLE "<<no<<" "<<D<<" "<<typ<<" "<<zi<<endl<<"MOD";for(int i=0;i<=D;i++)cout<<" "<<nmod_poly_get_coeff_ui(P,i);cout<<endl;
   for(int i=0;i<13;i++){cout<<"ROOT "<<i;for(int l=0;l<D;l++)cout<<" "<<nmod_poly_get_coeff_ui(roots[i].x,l);cout<<endl;}
   for(int i=0;i<13;i++)for(int j=i;j<13;j++){
    F r=mul(roots[i],roots[j]);cout<<i<<" "<<j;
    for(int l=0;l<D;l++)cout<<" "<<nmod_poly_get_coeff_ui(r.x,l);
    cout<<endl;
   }
   fq_nmod_poly_factor_clear(B,Kbase);fq_nmod_poly_clear(A,Kbase);
  }
  fq_nmod_ctx_clear(Kbase);nmod_poly_clear(P);flint_randclear(rng);
 }
}
